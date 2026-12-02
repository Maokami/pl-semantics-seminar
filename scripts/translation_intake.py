"""Select at most one chapter across open human and agent translation proposals."""
import base64
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
import re
import sys

from reader_feedback import REPO, api, pages
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'verso'))
from translation import ROOT, HEADER, chapter_paths, digest, queue, stamps

MANUSCRIPT = re.compile(r'verso/PLBook/Translations/Ch\d{2}\.lean$')


def trusted_translation(pr):
    return (pr.get('user', {}).get('login') == 'github-actions[bot]'
            and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO
            and pr.get('base', {}).get('ref') == 'curriculum-v1.2'
            and pr['title'].startswith('[Korean translation]'))


TERM_FILES = {'verso/PLBook/Glossary.lean', 'verso/term-evidence.json'}


def translation_files(pr):
    files = pages(f'repos/{REPO}/pulls/{pr["number"]}/files')
    if not any(MANUSCRIPT.fullmatch(f['filename']) for f in files):
        return []
    return [f for f in files if f['filename'] in TERM_FILES or MANUSCRIPT.fullmatch(f['filename'])]


MAX_INPUT_BYTES = 256 * 1024
STAMP_TIMEOUT = 10


def bounded_content(path):
    blob = api(path)
    if blob.get('encoding', 'base64') != 'base64' or blob.get('size', 0) > MAX_INPUT_BYTES:
        raise ValueError('Fingerprint input unavailable or too large')
    encoded = blob['content']
    if len(encoded) > MAX_INPUT_BYTES * 2:
        raise ValueError('Oversize encoded fingerprint input')
    content = base64.b64decode(encoded)
    if len(content) > MAX_INPUT_BYTES:
        raise ValueError('Oversize fingerprint input')
    return content


def merged_stamps(pr, changed_terms, number, source):
    # Pin all three trees. Only these two data files enter the three-way
    # merge, and only the trusted checkout supplies executable Python.
    base = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    head = pr['head']['sha']
    comparison = api(f'repos/{REPO}/compare/{base}...{head}')
    ancestor = comparison['merge_base_commit']['sha']
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'PLBook').mkdir()
        shutil.copyfile(ROOT / 'translation.py', root / 'translation.py')
        shutil.copyfile(source, root / 'PLBook' / source.name)
        for path in sorted(TERM_FILES):
            relative = Path(path).relative_to('verso')
            target = root / relative
            if (ROOT / relative).stat().st_size > MAX_INPUT_BYTES:
                raise ValueError('Oversize base terminology')
            shutil.copyfile(ROOT / relative, target)
            if path in changed_terms:
                endpoint = f'repos/{REPO}/contents/{path}'
                original, proposed = root / 'ancestor', root / 'proposed'
                original.write_bytes(bounded_content(f'{endpoint}?ref={ancestor}'))
                proposed.write_bytes(bounded_content(f'{endpoint}?ref={head}'))
                subprocess.run(['git', 'merge-file', '--', target, original, proposed],
                               check=True, timeout=STAMP_TIMEOUT, capture_output=True)
                if target.stat().st_size > MAX_INPUT_BYTES:
                    raise ValueError('Oversize merged terminology')
        output = subprocess.check_output([sys.executable, '-I', str(root / 'translation.py'),
                                          '--chapter', str(number)], text=True, timeout=STAMP_TIMEOUT,
                                         stderr=subprocess.PIPE)
        header = HEADER.match(output)
        if not header:
            raise ValueError('Canonical translator returned no fingerprints')
        return header.groups()


def fingerprint(files, pr=None):
    states = set()
    changed_terms = {f['filename'] for f in files if f['filename'] in TERM_FILES}
    chapters = [f for f in files if MANUSCRIPT.fullmatch(f['filename'])]
    if changed_terms and (not pr or not trusted_translation(pr) or len(chapters) != 1):
        return 'unknown'
    for file in chapters:
        number = int(Path(file['filename']).stem[2:])
        source = chapter_paths(number)[0]
        if not file.get('sha') or file.get('status') == 'removed' or not source.exists():
            states.add('unknown')
            continue
        try:
            # Contents API omits inline content above its size limit. Verify
            # the immutable revision and read text with universal newlines.
            if pr:
                path = f'repos/{REPO}/contents/{file["filename"]}?ref={pr["head"]["sha"]}'
            else:
                path = f'repos/{REPO}/git/blobs/{file["sha"]}'
            header = HEADER.match(bounded_content(path).decode().replace('\r\n', '\n').replace('\r', '\n'))
            expected = merged_stamps(pr, changed_terms, number, source) if changed_terms else stamps(source.read_text())
            states.add('unknown' if not header else 'current' if header.groups() == expected else 'stale')
        except (subprocess.SubprocessError, ValueError, KeyError):
            states.add('unknown')
    if 'stale' in states:
        return 'stale'
    return 'current' if states == {'current'} else 'unknown'


def translation_blocker(issue):
    return ('pull_request' not in issue and issue.get('user', {}).get('login') == 'github-actions[bot]'
            and '<!-- gh-aw-workflow-id: korean-translation -->' in (issue.get('body') or ''))


def select():
    pending = queue()
    if not pending:
        return None, 'All chapters are up to date.'
    for issue in pages(f'repos/{REPO}/issues?state=open'):
        if translation_blocker(issue):
            return None, f'Agent reported a blocker: {issue["html_url"]}'
    for pr in pages(f'repos/{REPO}/pulls?state=open&base=curriculum-v1.2'):
        files = translation_files(pr)
        if files:
            return None, (f'Translation review in progress: {pr["html_url"]} '
                          f'blocked_by=#{pr["number"]} state={fingerprint(files, pr)}')
    # Respect a closed, unmerged proposal for exactly this source and terminology.
    closed = pages(f'repos/{REPO}/pulls?state=closed&base=curriculum-v1.2')
    decisions = {m for pr in closed if not pr['merged_at'] and trusted_translation(pr)
                 for m in re.findall(r'<!-- translation: ([0-9a-f]{64}) -->', pr['body'] or '')}
    for n in pending:
        key = digest(':'.join(stamps(chapter_paths(n)[0].read_text())))
        if key not in decisions:
            return (n, key), f'Selected chapter {n:02}.'
    return None, 'Remaining revisions already have closed proposals. A maintainer can reopen one.'


def main():
    result, message = select()
    print(message)
    with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as stream:
        print(message, file=stream)
    if ' blocked_by=' in message:
        with Path(os.environ['GITHUB_OUTPUT']).open('a') as stream:
            for field in message.split()[-2:]:
                print(field, file=stream)
    if result:
        n, key = result
        with Path(os.environ['GITHUB_OUTPUT']).open('a') as stream:
            print(f'chapter={n:02}\nkey={key}', file=stream)


if __name__ == '__main__':
    main()
