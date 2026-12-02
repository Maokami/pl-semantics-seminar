"""Select at most one chapter across open human and agent translation proposals."""
import base64
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory
from urllib.parse import quote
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


def merged_stamps(pr, number, source):
    # GitHub constructs this tree from the live base and PR. Never import PR code.
    ref = quote(f'refs/pull/{int(pr["number"])}/merge', safe='')
    commit = api(f'repos/{REPO}/commits/{ref}')
    base = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    if [p['sha'] for p in commit['parents']] != [base, pr['head']['sha']]:
        raise ValueError('Merge preview has changed')
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'PLBook').mkdir()
        shutil.copyfile(ROOT / 'translation.py', root / 'translation.py')
        shutil.copyfile(source, root / 'PLBook' / source.name)
        for path in sorted(TERM_FILES):
            blob = api(f'repos/{REPO}/contents/{path}?ref={commit["sha"]}')
            (root / Path(path).relative_to('verso')).write_bytes(base64.b64decode(blob['content']))
        output = subprocess.check_output([sys.executable, '-I', str(root / 'translation.py'),
                                          '--chapter', str(number)], text=True, stderr=subprocess.PIPE)
        header = HEADER.match(output)
        if not header:
            raise ValueError('Canonical translator returned no fingerprints')
        return header.groups()


def fingerprint(files, pr=None):
    states = set()
    changed_terms = any(f['filename'] in TERM_FILES for f in files)
    if changed_terms and pr is None:
        return 'unknown'
    for file in files:
        if not MANUSCRIPT.fullmatch(file['filename']):
            continue
        number = int(Path(file['filename']).stem[2:])
        source = chapter_paths(number)[0]
        if not file.get('sha') or file.get('status') == 'removed' or not source.exists():
            states.add('unknown')
            continue
        # The files API identifies the immutable PR blob even for forked PRs.
        try:
            blob = api(f'repos/{REPO}/git/blobs/{file["sha"]}')
            header = HEADER.match(base64.b64decode(blob['content']).decode())
            expected = merged_stamps(pr, number, source) if changed_terms else stamps(source.read_text())
            states.add('unknown' if not header else 'current' if header.groups() == expected else 'stale')
        except (subprocess.CalledProcessError, ValueError, KeyError):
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
