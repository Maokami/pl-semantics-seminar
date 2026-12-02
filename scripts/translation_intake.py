"""Select at most one chapter across open human and agent translation proposals."""
import base64
import os
import subprocess
from pathlib import Path
import re
import sys

from reader_feedback import REPO, api, pages
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'verso'))
from translation import HEADER, chapter_paths, digest, queue, stamps

MANUSCRIPT = re.compile(r'verso/PLBook/Translations/Ch\d{2}\.lean$')


def trusted_translation(pr):
    return (pr.get('user', {}).get('login') == 'github-actions[bot]'
            and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO
            and pr.get('base', {}).get('ref') == 'curriculum-v1.2'
            and pr['title'].startswith('[Korean translation]'))


def translation_files(pr):
    return [f for f in pages(f'repos/{REPO}/pulls/{pr["number"]}/files')
            if MANUSCRIPT.fullmatch(f['filename'])]


def fingerprint(files):
    states = set()
    for file in files:
        number = int(Path(file['filename']).stem[2:])
        source = chapter_paths(number)[0]
        if not file.get('sha') or file.get('status') == 'removed' or not source.exists():
            states.add('unknown')
            continue
        # The files API identifies the immutable PR blob even for forked PRs.
        try:
            blob = api(f'repos/{REPO}/git/blobs/{file["sha"]}')
            header = HEADER.match(base64.b64decode(blob['content']).decode())
        except (subprocess.CalledProcessError, ValueError, KeyError):
            header = None
        states.add('unknown' if not header else
                   'current' if header.groups() == stamps(source.read_text()) else 'stale')
    if 'stale' in states:
        return 'stale'
    return 'current' if states == {'current'} else 'unknown'


def select():
    pending = queue()
    if not pending:
        return None, 'All chapters are up to date.'
    for issue in pages(f'repos/{REPO}/issues?state=open'):
        if ('pull_request' not in issue and issue.get('user', {}).get('login') == 'github-actions[bot]'
                and '<!-- gh-aw-workflow-id: korean-translation -->' in (issue['body'] or '')):
            return None, f'Agent reported a blocker: {issue["html_url"]}'
    for pr in pages(f'repos/{REPO}/pulls?state=open&base=curriculum-v1.2'):
        files = translation_files(pr)
        if files:
            return None, (f'Translation review in progress: {pr["html_url"]} '
                          f'blocked_by=#{pr["number"]} state={fingerprint(files)}')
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
