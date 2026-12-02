"""Contracts at the Actions and Python boundaries for recovery."""
import base64
import json
import os
import shutil
from datetime import datetime, timezone
from pathlib import Path
import subprocess
import sys
import unittest
from tempfile import TemporaryDirectory
from unittest.mock import patch

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import automation_reconcile as reconcile
import feedback_actions as feedback
import merge_translation as merge
import review_capacity as capacity
import translation_intake as intake


def workflow(name):
    return yaml.load((ROOT / '.github/workflows' / name).read_text(), Loader=yaml.BaseLoader)


class WorkflowRecoveryTests(unittest.TestCase):
    def test_merge_uses_proposed_terminology_and_current_base_chapter(self):
        # Add a term which occurs in Ch03 and regenerate its headers with the
        # canonical translation CLI. Only the fake API can supply this term.
        name = 'verso/PLBook/Translations/Ch03.lean'
        glossary_path = 'verso/PLBook/Glossary.lean'
        glossary = (ROOT / glossary_path).read_text().replace('*\n  * metavariable\n',
                '*\n  * premise\n  * 전제\n  * An inference premise.\n  * Session 1\n*\n  * metavariable\n')
        with TemporaryDirectory() as tmp:
            data = Path(tmp)
            (data / 'PLBook').mkdir()
            (data / 'PLBook/Glossary.lean').write_text(glossary)
            for path in ('translation.py', 'term-evidence.json', 'PLBook/Ch03.lean'):
                shutil.copy(ROOT / 'verso' / path, data / path)
            header = subprocess.check_output([sys.executable, str(data / 'translation.py'), '--chapter', '3'], text=True)
        sha = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
        pr = {'draft': False, 'number': 49, 'title': '[Korean translation] Ch03', 'user': {'login': 'github-actions[bot]'},
              'head': {'repo': {'full_name': merge.REPO}, 'sha': 'prhead'}, 'base': {'ref': reconcile.BASE}}
        files = [{'filename': name, 'status': 'added', 'sha': 'chapter'},
                 {'filename': glossary_path, 'status': 'modified', 'sha': 'glossary'}]
        def response(path):
            if '/git/ref/' in path:
                return {'object': {'sha': sha}}
            if '/commits/' in path:
                return {'sha': 'mergecommit', 'parents': [{'sha': sha}, {'sha': 'prhead'}]}
            content = (glossary if 'Glossary.lean' in path else (ROOT / 'verso/term-evidence.json').read_text()
                       if 'term-evidence.json' in path else header)
            return {'content': base64.b64encode(content.encode()).decode()}
        status = {'context': 'Textbook verification', 'state': 'success', 'creator': {'login': 'github-actions[bot]'}}
        original = subprocess.run
        writes = []
        def capture(cmd, *args, **kwargs):
            if cmd[:2] == ['gh', 'api']:
                writes.append(cmd)
                return
            return original(cmd, *args, **kwargs)
        with TemporaryDirectory() as tmp:
            base_chapter = Path(tmp, 'Ch03.lean')
            shutil.copy(ROOT / 'verso/PLBook/Ch03.lean', base_chapter)
            for expected in (True, False):
                with self.subTest(current=expected), patch.object(merge, 'pages', side_effect=[[pr], [], files, [status]]), patch.object(
                        merge, 'owner_approved', return_value=True), patch.object(intake, 'api', side_effect=response), patch.object(
                        intake, 'chapter_paths', return_value=(base_chapter, None)), patch.object(merge, 'api', side_effect=response), patch.object(
                        subprocess, 'run', side_effect=capture):
                    writes.clear()
                    self.assertEqual(merge.merge_one(), expected)
                    self.assertEqual(bool(writes), expected)
                with base_chapter.open('a') as stream:
                    stream.write('New English source.\n')
        self.assertEqual(intake.fingerprint(files), 'unknown')
        with patch.object(intake, 'api', side_effect=response):
            self.assertEqual(intake.fingerprint(files, dict(pr, head={'sha': 'newhead'})), 'unknown')

    def test_bot_verification_wakes_merge_after_status(self):
        job = workflow('reader-feedback-followup.yml')['jobs'].get('wake_merge', {})
        self.assertEqual(job.get('needs'), 'status')
        self.assertIn("github.actor == 'github-actions[bot]'", job['if'])
        self.assertEqual(job['permissions'], {'actions': 'write'})
        self.assertIn('gh workflow run translation-merge.yml', job['steps'][0]['run'])

    def test_privileged_workflow_configuration(self):
        refresh = workflow('maintenance-status.yml')
        job = refresh['jobs']['reconcile']
        self.assertIn('TEXTBOOK_AI_MODE', job['steps'][-1]['env'])
        self.assertEqual(job['permissions'], {'actions': 'write', 'contents': 'read', 'issues': 'read', 'deployments': 'read',
                                              'pull-requests': 'read', 'statuses': 'read'})
        self.assertEqual(job['steps'][0]['with']['ref'], reconcile.BASE)
        self.assertEqual(job['steps'][0]['with']['fetch-depth'], '0')
        self.assertEqual(job['steps'][0]['with']['persist-credentials'], 'false')
        self.assertIn('vars.RECONCILE_DRY_RUN', job['steps'][-1]['env']['RECONCILE_DRY_RUN'])
        self.assertIn('inputs.dry_run', job['steps'][-1]['env']['RECONCILE_DRY_RUN'])
        self.assertEqual(job['steps'][-1]['run'], 'python3 scripts/automation_reconcile.py')
        self.assertEqual(refresh['on']['discussion_comment']['types'], ['created', 'edited', 'deleted'])
        self.assertIn('category_changed', refresh['on']['discussion']['types'])
        self.assertIn('deleted', refresh['on']['discussion']['types'])
        self.assertNotIn('if', refresh['jobs']['refresh'])
        self.assertEqual(refresh['jobs']['refresh']['permissions']['discussions'], 'read')
        self.assertEqual(refresh['on']['workflow_dispatch']['inputs']['dry_run']['default'], 'true')
        pages = workflow('pages.yml')
        self.assertEqual(pages['concurrency'], {'group': 'pages-publish-${{ github.ref }}', 'cancel-in-progress': 'false'})
        self.assertEqual(pages['jobs']['chain']['needs'], 'publish')
        self.assertEqual(pages['jobs']['chain']['if'], "success() && github.actor == 'github-actions[bot]'")
        self.assertEqual(pages['jobs']['chain']['permissions'], {'actions': 'write'})
        self.assertIn('published_sha=', pages['jobs']['chain']['steps'][0]['run'])
        follow = workflow(reconcile.FOLLOWUP)
        inputs = follow['on']['workflow_dispatch']['inputs']
        self.assertEqual(inputs['retry_failed']['default'], 'true')
        self.assertEqual(inputs['published_sha']['type'], 'string')
        self.assertIn('Recover missing textbook verification', follow['run-name'])
        matrix = workflow('translation-merge.yml')['jobs']['follow_up']['strategy']['matrix']['workflow']
        self.assertEqual(set(matrix), {'pages.yml', 'korean-translation.lock.yml', 'maintenance-triage.lock.yml'})
        self.assertEqual(follow['jobs']['plan']['permissions']['deployments'], 'read')

    def test_r4_checks_latest_run_and_repeats_intake(self):
        now = datetime.now(timezone.utc).isoformat()
        run = {'id': 46928217536, 'head_sha': 'head', 'status': 'completed', 'conclusion': 'failure', 'created_at': now,
               'run_attempt': 1, 'actor': {'login': 'github-actions[bot]'}, 'event': 'workflow_dispatch'}
        model = dict(run, id=1234)
        workflow_name = 'maintenance-triage.lock.yml'
        def jobs(path):
            step = 'Execute agent' if '/1234/' in path else 'Download container images'
            return {'jobs': [{'name': 'agent', 'conclusion': 'failure', 'steps': [{'name': step, 'conclusion': 'failure'}]}]}
        for mode, recent, expected in [('manual', [run], []), ('auto', [model, run], []),
                                      ('auto', [dict(run, status='queued', conclusion=None), run], []),
                                      ('auto', [run, dict(run, id=88)], [('rerun', run['id'])])]:
            with self.subTest(mode=mode, recent=recent), patch.dict(reconcile.os.environ, {'TEXTBOOK_AI_MODE': mode}), patch.object(
                    reconcile, 'api', return_value={'sha': 'head', 'commit': {'committer': {'date': now}}}), patch.object(
                    reconcile, 'pages', return_value=[]), patch.object(reconcile, 'needs_pages', return_value=False), patch.object(
                    reconcile, 'needs_translation', return_value=False), patch.object(capacity, 'api', side_effect=jobs), patch.object(
                    reconcile, 'history', side_effect=lambda name, *a: recent if name == workflow_name else []):
                self.assertEqual(list(reconcile.plan()), expected)

    def test_terminal_pages_failure_is_not_publication(self):
        now = datetime.now(timezone.utc)
        head = {'sha': 'head', 'commit': {'committer': {'date': '2020-01-01T00:00:00Z'}}}
        run = {'status': 'completed', 'head_sha': 'head', 'event': 'workflow_dispatch', 'actor': {'login': 'github-actions[bot]'}}
        with patch.object(reconcile, 'published_head', return_value='old'), patch.object(reconcile, 'api', return_value={'files': [{'filename':'verso/Main.lean'}]}):
            for conclusion in ('cancelled', 'failure'):
                self.assertTrue(reconcile.needs_pages(head, [dict(run, conclusion=conclusion)], now))

    def test_r2_ignores_document_only_commit(self):
        with TemporaryDirectory() as tmp:
            def git(*args):
                return subprocess.check_output(['git', '-C', tmp, '-c', 'user.name=CI', '-c', 'user.email=ci@example.org', *args], text=True).strip()
            git('init', '-q')
            path = Path(tmp, 'verso/PLBook/Ch03.lean')
            path.parent.mkdir(parents=True)
            path.write_text('chapter')
            git('add', '.')
            git('commit', '-qm', 'chapter')
            previous = git('rev-parse', 'HEAD')
            run = {'head_sha': previous, 'created_at': '2026-12-02T17:00:00Z', 'status': 'completed'}
            cwd = os.getcwd()
            try:
                os.chdir(tmp)
                with patch.object(reconcile, 'queue', return_value=[3]), patch.object(reconcile, 'iter_pages', return_value=[]):
                    for file, expected in ((Path(tmp, 'README.md'), False), (path, True)):
                        file.write_text('changed')
                        git('add', '.')
                        git('commit', '-qm', 'change')
                        head = {'sha': git('rev-parse', 'HEAD'), 'commit': {'committer': {'date': '2026-12-02T18:00:00Z'}}}
                        self.assertEqual(reconcile.needs_translation(head, [], [run]), expected)
            finally:
                os.chdir(cwd)

    def test_hold_reads_second_page_inside_window(self):
        now = datetime.now(timezone.utc)
        run = {'head_sha': 'head', 'created_at': now.isoformat(), 'conclusion': 'success'}
        failed = dict(run, conclusion='failure', id=123, html_url='failed-run')
        with patch.object(capacity, 'api', side_effect=[{'workflow_runs': [run] * 50}, {'workflow_runs': [failed]}]), patch.object(
                capacity, 'infra_start_failure', return_value=False):
            self.assertIn('failed-run', capacity.hold_reason('maintenance-triage', {'HAS_KEY':'true', 'GITHUB_SHA':'head'}, now) or '')

    def test_closed_translation_blocker_releases_only_newer_receipt(self):
        head = {'sha': 'same'}
        run = {'head_sha': 'same', 'created_at': '2026-12-02T17:00:00Z'}
        issue = {'user': {'login': 'github-actions[bot]'}, 'closed_at': '2026-12-02T17:05:00Z',
                 'body': '<!-- gh-aw-workflow-id: korean-translation -->'}
        for item, expected in ((issue, True), (dict(issue, closed_at=run['created_at']), False),
                               (dict(issue, user={'login': 'reader'}), False)):
            with patch.object(reconcile, 'queue', return_value=[3]), patch.object(
                    reconcile, 'iter_pages', side_effect=lambda path: [item] if '/issues?' in path else []):
                self.assertEqual(reconcile.needs_translation(head, [], [run]), expected)

    def test_followup_tracks_pr_branch_only_for_its_own_workflow(self):
        run = {'head_branch': 'proposal', 'head_repository': {'full_name': reconcile.REPO}, 'event': 'pull_request_target'}
        with patch.object(reconcile, 'api', return_value={'workflow_runs': [run]}):
            self.assertEqual(reconcile.history(reconcile.FOLLOWUP), [run])
            self.assertEqual(reconcile.history(reconcile.TRANSLATE), [])

    def test_delayed_publish_event_cannot_replace_current_notification(self):
        with TemporaryDirectory() as tmp, patch.object(feedback, 'published_head', return_value='deployed'), patch.object(feedback, 'pages') as reads:
            event = Path(tmp, 'event')
            event.write_text(json.dumps({'workflow_run': {'name': 'Publish textbook', 'head_sha': 'superseded'}}))
            with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_run', 'GITHUB_EVENT_PATH': str(event)}):
                feedback.main()
                reads.assert_not_called()

    def test_intake_skips_unrelated_files_and_holds_open_blocker(self):
        issue = {'user': {'login': 'github-actions[bot]'}, 'html_url': 'issue/6',
                 'body': '<!-- gh-aw-workflow-id: korean-translation -->'}
        with patch.object(intake, 'queue', return_value=[3]), patch.object(intake, 'pages', return_value=[{}, issue]):
            self.assertEqual(intake.select(), (None, 'Agent reported a blocker: issue/6'))
        with patch.object(intake, 'pages', return_value=[{'filename': 'verso/PLBook/Glossary.lean'}]):
            self.assertEqual(intake.translation_files({'number': 71}), [])
