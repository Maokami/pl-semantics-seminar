"""Select at most one chapter across open human and agent translation proposals."""
import base64
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic
from pathlib import Path
import re
import sys

from reader_feedback import REPO, api, pages
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'verso'))
from translation import ROOT, HEADER, chapter_paths, digest, queue, stamps

MANUSCRIPT = re.compile(r'verso/PLBook/Translations/Ch\d{2}\.lean$')


def trusted_translation(pr):
    return ((pr.get('user') or {}).get('login') == 'github-actions[bot]'
            and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO
            and pr.get('base', {}).get('ref') == 'curriculum-v1.2'
            and pr['title'].startswith('[Korean translation]'))


TERM_FILES = {'verso/PLBook/Glossary.lean', 'verso/term-evidence.json'}


def translation_files(pr):
    files = pages(f'repos/{REPO}/pulls/{pr["number"]}/files')
    chapters = {f['filename'] for f in files if MANUSCRIPT.fullmatch(f['filename'])}
    if not chapters:
        return []
    relevant = chapters | TERM_FILES | {path.replace('/Translations/', '/') for path in chapters}
    return [f for f in files if f['filename'] in relevant]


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


def merge_ancestor(head):
    base = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    comparison = api(f'repos/{REPO}/compare/{base}...{head}')
    return comparison['merge_base_commit']['sha']


def merged_file(path, status, ancestor, head):
    """Read the file that a clean three-way merge would place at this path."""
    endpoint = f'repos/{REPO}/contents/{path}'
    proposed = bounded_content(f'{endpoint}?ref={head}')
    local = ROOT / Path(path).relative_to('verso')
    if status == 'added' and not local.exists():
        return proposed
    if not local.is_file() or local.stat().st_size > MAX_INPUT_BYTES:
        raise ValueError('Missing or oversize base file')
    base = local.read_bytes()
    if base == proposed:
        return proposed
    if status != 'modified':
        raise ValueError('Conflicting or unsupported file change')
    original = bounded_content(f'{endpoint}?ref={ancestor}')
    if base == original:
        return proposed
    if proposed == original:
        return base
    # Use the squash strategy itself. Older supported Git versions cannot
    # select ort's histogram algorithm with merge-file.
    with TemporaryDirectory() as tmp:
        deadline = monotonic() + STAMP_TIMEOUT
        env = {'PATH': os.environ['PATH'], 'GIT_CONFIG_NOSYSTEM': '1', 'GIT_CONFIG_GLOBAL': os.devnull}

        def git(*args):
            subprocess.run(['git', '-c', 'user.name=Fingerprint', '-c', 'user.email=local@invalid', *args],
                           cwd=tmp, env=env, check=True, capture_output=True, timeout=max(0, deadline - monotonic()))

        target = Path(tmp) / 'content'
        git('init', '-q', '--template=', '-b', 'ancestor')
        target.write_bytes(original)
        git('add', 'content')
        git('commit', '-qm', 'ancestor')
        for branch, content in (('proposal', proposed), ('base', base)):
            git('switch', '-qc', branch, 'ancestor')
            target.write_bytes(content)
            git('commit', '-qam', branch)
        git('merge', '--squash', '-s', 'ort', 'proposal')
        merged = target.read_bytes()
    if len(merged) > MAX_INPUT_BYTES:
        raise ValueError('Oversize merged file')
    return merged


def merged_stamps(changed_terms, ancestor, head, number, english):
    # Only the trusted checkout supplies executable Python.
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'PLBook').mkdir()
        shutil.copyfile(ROOT / 'translation.py', root / 'translation.py')
        (root / 'PLBook' / f'Ch{number:02}.lean').write_text(english)
        for path in sorted(TERM_FILES):
            relative = Path(path).relative_to('verso')
            target = root / relative
            if path in changed_terms:
                target.write_bytes(merged_file(path, changed_terms[path], ancestor, head))
            else:
                if (ROOT / relative).stat().st_size > MAX_INPUT_BYTES:
                    raise ValueError('Oversize base terminology')
                shutil.copyfile(ROOT / relative, target)
        output = subprocess.check_output([sys.executable, '-I', str(root / 'translation.py'),
                                          '--chapter', str(number)], text=True, timeout=STAMP_TIMEOUT,
                                         stderr=subprocess.PIPE)
        header = HEADER.match(output)
        if not header:
            raise ValueError('Canonical translator returned no fingerprints')
        return header.groups()


def fingerprint(files, pr=None):
    states = set()
    changed_terms = {f['filename']: f['status'] for f in files if f['filename'] in TERM_FILES}
    chapters = [f for f in files if MANUSCRIPT.fullmatch(f['filename'])]
    if changed_terms and (not pr or not trusted_translation(pr) or len(chapters) != 1):
        return 'unknown'
    changes = {f['filename']: f for f in files}
    for file in chapters:
        number = int(Path(file['filename']).stem[2:])
        source = chapter_paths(number)[0]
        english_path = file['filename'].replace('/Translations/', '/')
        english_file = changes.get(english_path)
        if english_file and not pr:
            states.add('unknown')
            continue
        if not file.get('sha') or file.get('status') == 'removed' or (not source.exists() and not english_file):
            states.add('unknown')
            continue
        try:
            if pr:
                head = pr['head']['sha']
                ancestor = merge_ancestor(head) if changed_terms or english_file or file['status'] == 'modified' else None
                content = merged_file(file['filename'], file['status'], ancestor, head)
            else:
                content = bounded_content(f'repos/{REPO}/git/blobs/{file["sha"]}')
            header = HEADER.match(content.decode().replace('\r\n', '\n').replace('\r', '\n'))
            if english_file:
                raw = merged_file(english_path, english_file['status'], ancestor, head)
                english = raw.decode().replace('\r\n', '\n').replace('\r', '\n')
            else:
                english = source.read_text()
            expected = merged_stamps(changed_terms, ancestor, head, number, english) if changed_terms else stamps(english)
            states.add('unknown' if not header else 'current' if header.groups() == expected else 'stale')
        except (subprocess.SubprocessError, ValueError, KeyError):
            states.add('unknown')
    if 'stale' in states:
        return 'stale'
    return 'current' if states == {'current'} else 'unknown'


def translation_blocker(issue):
    return ('pull_request' not in issue and (issue.get('user') or {}).get('login') == 'github-actions[bot]'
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
