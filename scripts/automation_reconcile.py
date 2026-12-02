"""Recover missing workflow transitions from trusted repository state."""
from datetime import datetime, timedelta, timezone
import os
import subprocess
from pathlib import Path

from feedback_actions import needs_book_check, published_head
from reader_feedback import REPO, api, iter_pages, pages, trusted_proposal
from review_capacity import infra_start_failure
from translation_intake import queue, translation_blocker, translation_files, trusted_translation

BASE = 'curriculum-v1.2'
ROOT = f'repos/{REPO}'
TRANSLATE = 'korean-translation.lock.yml'
FOLLOWUP = 'reader-feedback-followup.yml'
PRODUCERS = (TRANSLATE, 'maintenance-triage.lock.yml', 'reader-feedback.lock.yml', 'seminar-brief.lock.yml')
GRACE = timedelta(minutes=10)


def timestamp(value):
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def history(workflow, since=None):
    # Keep receipts even when other branches or PR activity fill the first page.
    recent: list[dict] = []
    page = 1
    per_page = 100 if since else 10
    while True:
        runs = api(f'{ROOT}/actions/workflows/{workflow}/runs?per_page={per_page}&page={page}')['workflow_runs']
        recent.extend(run for run in runs if (run['head_branch'] == BASE or
                      (workflow == FOLLOWUP and run.get('event') == 'pull_request_target'))
                      and (run.get('head_repository') or {}).get('full_name') == REPO)
        if len(runs) < per_page or (since and runs[-1]['created_at'] < since) or (not since and recent):
            return recent
        page += 1


def needs_pages(head, runs, now):
    sha = head['sha']
    if now - timestamp(head['commit']['committer']['date']) < GRACE:
        return False
    if any(r['head_sha'] == sha and (r['status'] != 'completed' or (r['conclusion'] == 'success'
           and r['event'] == 'workflow_dispatch' and r['actor']['login'] == 'github-actions[bot]')) for r in runs):
        return False
    deployed = published_head()
    if not deployed or deployed == sha:
        return False
    files = api(f'{ROOT}/compare/{deployed}...{sha}')['files']
    return len(files) >= 300 or any(path.startswith(('verso/', 'feedback/reviews/')) or
                                    path == '.github/workflows/pages.yml' for file in files
                                    for path in (file['filename'], file.get('previous_filename', '')))


def input_fingerprint(sha):
    # Recursive ls-tree records include each path and immutable blob ID. This
    # also handles renames and compares complete trees beyond the API diff cap.
    tree = subprocess.check_output(['git', 'ls-tree', '-r', sha, '--', 'verso/PLBook', 'verso/term-evidence.json'],
                                   text=True).splitlines()
    return [row for row in tree if translation_path(row.split('\t', 1)[1])]


def translation_path(path):
    return (path in ('verso/PLBook/Glossary.lean', 'verso/term-evidence.json')
            or path.startswith('verso/PLBook/Translations/')
            or (path.startswith('verso/PLBook/Ch') and path.endswith('.lean') and path.count('/') == 2))


def needs_translation(head, opened, runs):
    if not queue() or any(translation_files(pr) for pr in opened):
        return False
    if not runs:
        return True
    latest = runs[0]
    if latest['head_sha'] != head['sha'] and input_fingerprint(latest['head_sha']) != input_fingerprint(head['sha']):
        return True
    since = latest['created_at']
    issues = iter_pages(f'{ROOT}/issues?state=closed&sort=updated&direction=desc&since={since}')
    if any(translation_blocker(issue) and issue['closed_at'] > since for issue in issues):
        return True
    for pr in iter_pages(f'{ROOT}/pulls?state=closed&base={BASE}&sort=updated&direction=desc'):
        if pr['updated_at'] < since:
            break
        if pr['closed_at'] > since and (trusted_translation(pr) or translation_files(pr)):
            return True
    return False


def needs_followup(opened, runs, now):
    if any(r['status'] != 'completed' for r in runs):
        return False
    for pr in opened:
        if (pr['user']['login'] != 'github-actions[bot]' or (pr['head'].get('repo') or {}).get('full_name') != REPO
                or not (trusted_translation(pr) or trusted_proposal(pr))
                or now - timestamp(pr['updated_at']) < GRACE):
            continue
        statuses = api(f'{ROOT}/commits/{pr["head"]["sha"]}/status')['statuses']
        existing = next((s for s in statuses if s['context'] == 'Textbook verification'), None)
        if existing:
            if needs_book_check(existing):
                return True
            continue
        received = any(r['event'] == 'workflow_dispatch' and r['conclusion'] == 'success'
                       and r['display_title'] == 'Recover missing textbook verification'
                       and r['created_at'] >= pr['updated_at'] for r in runs)
        if not received:
            return True
    return False


def plan():
    head = api(f'{ROOT}/commits/{BASE}')
    now = datetime.now(timezone.utc)
    opened = pages(f'{ROOT}/pulls?state=open&base={BASE}')
    since = head['commit']['committer']['date']
    if needs_pages(head, history('pages.yml', since), now):
        yield 'pages.yml', {}
    translations = history(TRANSLATE)
    request_translation = needs_translation(head, opened, translations)
    if request_translation:
        yield TRANSLATE, {}
    bots = [pr for pr in opened if pr['user']['login'] == 'github-actions[bot]']
    if bots and needs_followup(bots, history(FOLLOWUP, min(pr['updated_at'] for pr in bots)), now):
        yield FOLLOWUP, {'retry_failed': 'false'}
    if (os.environ.get('TEXTBOOK_AI_MODE') or 'auto') != 'auto':
        return
    for workflow in PRODUCERS:
        if workflow == TRANSLATE and request_translation:
            continue
        recent = translations if workflow == TRANSLATE else history(workflow)
        if not recent:
            continue
        run = recent[0]
        # Re-evaluate intake and capacity on the same revision. In particular,
        # do not replay an owner's explicit request or an obsolete PR review.
        automated = (run.get('event') in ('push', 'schedule', 'issues', 'issue_comment', 'workflow_run')
                     or (run.get('event') == 'workflow_dispatch' and run['actor']['login'] == 'github-actions[bot]'))
        if (automated and run['head_sha'] == head['sha'] and run['status'] == 'completed'
                and run['conclusion'] == 'failure' and run['run_attempt'] == 1
                and now - timestamp(run['created_at']) <= timedelta(hours=6)
                and infra_start_failure(run['id'])):
            yield 'rerun', int(run['id'])


def execute(action, value):
    if action == 'rerun':
        api(f'{ROOT}/actions/runs/{value}/rerun', {})
    else:
        api(f'{ROOT}/actions/workflows/{action}/dispatches', {'ref': BASE, 'inputs': value})


def main():
    dry = os.environ.get('RECONCILE_DRY_RUN', '').lower() == 'true'
    actions = list(plan())
    if not actions:
        report('Dry run · No action.' if dry else 'No action.')
    for action, value in actions:
        if not dry:
            execute(action, value)
        report(f'{"Dry run" if dry else "Requested"} · {action} {value}')


def report(message):
    print(message, flush=True)
    if os.environ.get('GITHUB_STEP_SUMMARY'):
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as out:
            print(message, file=out)


if __name__ == '__main__':
    main()
