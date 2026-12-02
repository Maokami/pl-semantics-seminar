"""Recover missing workflow transitions from trusted repository state."""
from datetime import datetime, timedelta, timezone
import os
from pathlib import Path

from reader_feedback import REPO, api, pages, trusted_proposal
from review_capacity import infra_start_failure
from translation_intake import queue, translation_files, trusted_translation

BASE = 'curriculum-v1.2'
ROOT = f'repos/{REPO}'
TRANSLATE = 'korean-translation.lock.yml'
FOLLOWUP = 'reader-feedback-followup.yml'
PRODUCERS = (TRANSLATE, 'maintenance-triage.lock.yml', 'pr-revision.lock.yml',
             'reader-correction.lock.yml', 'reader-feedback.lock.yml', 'seminar-brief.lock.yml')
GRACE = timedelta(minutes=10)


def timestamp(value):
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def published_head():
    for deployment in pages(f'{ROOT}/deployments?environment=github-pages'):
        statuses = api(f'{ROOT}/deployments/{deployment["id"]}/statuses?per_page=1')
        if statuses and statuses[0]['state'] == 'success':
            return deployment['sha']
    return None


def history(workflow, since=None):
    # Keep receipts even when other branches or PR activity fill the first page.
    recent: list[dict] = []
    page = 1
    while True:
        runs = api(f'{ROOT}/actions/workflows/{workflow}/runs?per_page=100&page={page}')['workflow_runs']
        recent.extend(run for run in runs if run['head_branch'] == BASE
                      and (run.get('head_repository') or {}).get('full_name') == REPO)
        if len(runs) < 100 or (since and runs[-1]['created_at'] < since) or (not since and len(recent) >= 5):
            return recent
        page += 1


def needs_pages(head, runs, now):
    sha = head['sha']
    if now - timestamp(head['commit']['committer']['date']) < GRACE:
        return False
    if any(r['head_sha'] == sha and (r['status'] != 'completed' or
           (r['event'] == 'workflow_dispatch' and r['actor']['login'] == 'github-actions[bot]')) for r in runs):
        return False
    deployed = published_head()
    if not deployed or deployed == sha:
        return False
    files = api(f'{ROOT}/compare/{deployed}...{sha}')['files']
    return len(files) >= 300 or any(path.startswith(('verso/', 'feedback/reviews/')) or
                                    path == '.github/workflows/pages.yml' for file in files
                                    for path in (file['filename'], file.get('previous_filename', '')))


def needs_translation(head, opened, runs):
    if not queue() or any(translation_files(pr) for pr in opened):
        return False
    since = head['commit']['committer']['date']
    for pr in pages(f'{ROOT}/pulls?state=closed&base={BASE}&sort=updated&direction=desc'):
        if pr['updated_at'] < since:
            break
        if pr['closed_at'] > since and (trusted_translation(pr) or translation_files(pr)):
            since = pr['closed_at']
    return not any(r['head_sha'] == head['sha'] and r['created_at'] >= since for r in runs)


def needs_followup(opened, runs, now):
    if any(r['status'] != 'completed' for r in runs):
        return False
    for pr in opened:
        if (pr['user']['login'] != 'github-actions[bot]' or (pr['head'].get('repo') or {}).get('full_name') != REPO
                or not (trusted_translation(pr) or trusted_proposal(pr))
                or now - timestamp(pr['updated_at']) < GRACE):
            continue
        if any(r['display_title'] == 'Recover missing textbook verification' and r['created_at'] >= pr['updated_at']
               for r in runs):
            continue
        statuses = api(f'{ROOT}/commits/{pr["head"]["sha"]}/status')['statuses']
        if not any(s['context'] == 'Textbook verification' for s in statuses):
            return True
    return False


def plan():
    head = api(f'{ROOT}/commits/{BASE}')
    now = datetime.now(timezone.utc)
    opened = pages(f'{ROOT}/pulls?state=open&base={BASE}')
    since = head['commit']['committer']['date']
    if needs_pages(head, history('pages.yml', since), now):
        yield 'pages.yml', {}
    translations = history(TRANSLATE, since)
    if needs_translation(head, opened, translations):
        yield TRANSLATE, {}
    bots = [pr for pr in opened if pr['user']['login'] == 'github-actions[bot]']
    if bots and needs_followup(bots, history(FOLLOWUP, min(pr['updated_at'] for pr in bots)), now):
        yield FOLLOWUP, {'retry_failed': 'false'}
    for workflow in PRODUCERS:
        recent = translations if workflow == TRANSLATE else history(workflow)
        for run in recent[:5]:
            if run['conclusion'] == 'success':
                break
            if (run['status'] == 'completed' and run['conclusion'] == 'failure' and run['run_attempt'] == 1
                    and now - timestamp(run['created_at']) <= timedelta(hours=6)
                    and infra_start_failure(run['id'])):
                yield 'rerun-failed-jobs', int(run['id'])


def main():
    dry = os.environ.get('RECONCILE_DRY_RUN', '').lower() == 'true'
    messages = []
    for action, value in plan():
        messages.append(f'{action} {value}')
        if dry:
            continue
        if action == 'rerun-failed-jobs':
            api(f'{ROOT}/actions/runs/{value}/rerun-failed-jobs', {})
        else:
            api(f'{ROOT}/actions/workflows/{action}/dispatches', {'ref': BASE, 'inputs': value})
    summary = ('Dry run' if dry else 'Reconciliation') + '\n' + ('\n'.join(messages) or 'No action.')
    print(summary)
    if os.environ.get('GITHUB_STEP_SUMMARY'):
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as out:
            print(summary, file=out)


if __name__ == '__main__':
    main()
