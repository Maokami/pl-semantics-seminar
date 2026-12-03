"""Choose automated or manual review before starting a metered agent."""
from datetime import datetime, timedelta, timezone
import os
import subprocess
from pathlib import Path

from reader_feedback import REPO, api, collect

GUIDE = f'https://github.com/{REPO}/blob/curriculum-v1.2/docs/review-recovery.ko.md'
FAILURE_HOLD_WINDOW = timedelta(hours=24)


def infra_start_failure(run_id):
    jobs = api(f'repos/{REPO}/actions/runs/{int(run_id)}/jobs?per_page=100')['jobs']
    failures = [(j['name'], s['name']) for j in jobs if j['conclusion'] == 'failure'
                for s in j.get('steps', []) if s['conclusion'] == 'failure']
    startup = {('agent', 'Download container images'), ('agent', 'Set up job')}
    return (any(failure in startup for failure in failures)
            and all(f in startup or f == ('conclusion', 'Handle agent failure') for f in failures)
            and all(j['name'] in ('agent', 'conclusion') for j in jobs if j['conclusion'] == 'failure'))


def recent_failure_hold(workflow: str, head_sha: str, now: datetime) -> tuple[dict, datetime] | None:
    """Return the failed run and hold expiry for this revision, or None."""
    # A skipped/noop success must not mask a failed model run.
    since = now - FAILURE_HOLD_WINDOW
    page = 1
    while True:
        runs = api(f'repos/{REPO}/actions/workflows/{workflow}.lock.yml/runs?per_page=50&page={page}')['workflow_runs']
        for run in runs:
            created = datetime.fromisoformat(run['created_at'].replace('Z', '+00:00'))
            if created < since:
                return None
            if (run['conclusion'] == 'failure' and run['head_sha'] == head_sha
                    and not infra_start_failure(run['id'])):
                return run, created + FAILURE_HOLD_WINDOW
        if len(runs) < 50:
            return None
        page += 1


def hold_reason(workflow, env, now):
    mode = env.get('TEXTBOOK_AI_MODE', '') or 'auto'
    if mode != 'auto':
        return f'TEXTBOOK_AI_MODE={mode}. Use the manual review queue.'
    if env.get('HAS_KEY') != 'true':
        return 'No Claude API credential is configured.'
    if workflow == 'pr-revision':
        return None  # Each admitted request is an explicit owner retry, not a timer.
    if env.get('GITHUB_EVENT_NAME') == 'workflow_dispatch' and not env.get('GITHUB_ACTOR', '').endswith('[bot]'):
        return None
    try:
        failure = recent_failure_hold(workflow, env['GITHUB_SHA'], now)
    except subprocess.CalledProcessError:
        return 'Actions run history is unavailable. Check GitHub status, API rate limits and actions:read access.'
    if failure is not None:
        run, _ = failure
        return f'This workflow failed on this revision during the past 24 hours ({run["html_url"]}).'
    return None


def manual_queue(workflow):
    repo = 'https://github.com/' + REPO
    if workflow == 'reader-feedback':
        try:
            items = collect()
        except (subprocess.CalledProcessError, RuntimeError, ValueError):
            return f'Queue lookup unavailable. [Open corrections on GitHub]({repo}/issues?q=is%3Aopen+label%3A%22textbook+feedback%22).'
        links = [f'- [{item["kind"]} #{item["number"]}]({item["url"]}) · revision `{item["key"][:12]}`' for item in items]
        return f'Pending feedback ({len(items)})' + ('\n\n' + '\n'.join(links) if links else '')
    if workflow == 'korean-translation':
        return f'[Translation queue and offline commands]({repo}/blob/curriculum-v1.2/docs/korean-translation.ko.md)'
    if workflow == 'maintenance-triage':
        return f'[Maintainer dashboard]({repo}/issues/27) · [Open proposals]({repo}/pulls)'
    if workflow == 'seminar-brief':
        return f'[Reader questions]({repo}/discussions/categories/q-a) · [Seminar briefs]({repo}/issues?q=label%3A%22seminar+agenda%22)'
    return f'[Open corrections]({repo}/issues?q=is%3Aopen+label%3A%22textbook+feedback%22)'


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('workflow', choices=['reader-feedback', 'reader-correction', 'maintenance-triage', 'seminar-brief', 'korean-translation', 'pr-revision'])
    workflow = parser.parse_args().workflow
    reason = hold_reason(workflow, os.environ, datetime.now(timezone.utc))
    with Path(os.environ['GITHUB_OUTPUT']).open('a') as out:
        print('ready=' + str(reason is None).lower(), file=out)
    if reason:
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as summary:
            print(f'**Manual review available** · {reason}\n\n{manual_queue(workflow)}\n\n'
                  f'[Open the queue and recovery options]({GUIDE}). Feedback remains on GitHub.', file=summary)


if __name__ == '__main__':
    main()
