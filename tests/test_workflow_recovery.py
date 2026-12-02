"""Contracts at the Actions and Python boundaries for recovery."""
import base64
import json
import os
import shutil
from datetime import datetime, timedelta, timezone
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
        # Independent base, ancestor and proposal. A real manuscript can add
        # or remove any glossary row without changing this oracle.
        table = ':::table +header\n*\n  * English\n  * Korean\n  * Meaning\n  * Source\n'
        ancestor = table + ':::\n'
        row = '*\n  * premise\n  * 전제\n  * Premise.\n  * Session 1\n'
        proposal = table + row + ':::\n'
        glossary = 'verso/PLBook/Glossary.lean'
        chapter = 'verso/PLBook/Translations/Ch03.lean'
        pr = {'draft': False, 'number': 49, 'title': '[Korean translation] Ch03', 'user': {'login': 'github-actions[bot]'},
              'head': {'repo': {'full_name': merge.REPO}, 'sha': 'prhead'}, 'base': {'ref': reconcile.BASE}}
        files = [{'filename': chapter, 'status': 'added', 'sha': 'chapter'},
                 {'filename': glossary, 'status': 'modified', 'sha': 'terms'}]
        status = {'context': 'Textbook verification', 'state': 'success', 'creator': {'login': 'github-actions[bot]'}}
        with TemporaryDirectory() as tmp:
            data = Path(tmp)
            (data / 'PLBook').mkdir()
            shutil.copy(ROOT / 'verso/translation.py', data / 'translation.py')
            source = data / 'PLBook/Ch03.lean'
            source.write_text('A premise.')
            (data / 'term-evidence.json').write_text('{}')
            vocab = data / 'PLBook/Glossary.lean'
            vocab.write_text(proposal)
            header = subprocess.check_output([sys.executable, str(data / 'translation.py'), '--chapter', '3'], text=True)
            sha = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
            def response(path):
                if '/git/ref/' in path:
                    return {'object': {'sha': sha}}
                if '/compare/' in path:
                    self.assertTrue(path.endswith(f'{sha}...prhead'))
                    return {'merge_base_commit': {'sha': 'ancestor'}}
                if '/commits/' in path:  # The stale GitHub merge ref must be irrelevant.
                    return {'sha': 'stale', 'parents': [{'sha': 'previous-base'}, {'sha': 'prhead'}]}
                if '/contents/' + glossary in path:
                    content = {'prhead': proposed_data, 'ancestor': ancestor}[path.split('?ref=')[1]]
                elif '/Translations/Ch03.lean' in path or path.endswith('/git/blobs/chapter'):
                    content = revision
                else:
                    self.fail(path)
                return {'content': base64.b64encode(content.encode()).decode(), 'size': len(content.encode()),
                        'encoding': 'base64'}
            runner = subprocess.run
            writes = []
            def capture(cmd, *args, **kwargs):
                if cmd[:2] == ['gh', 'api']:
                    writes.append(cmd)
                    return
                return runner(cmd, *args, **kwargs)
            for label, base_terms, english, revision, proposed_data, expected in (
                    ('old merge ref', ancestor, 'A premise.', header, proposal, True),
                    ('independent base glossary edit', 'Base note.\n' + ancestor, 'A premise.', header, proposal, True),
                    ('CRLF', ancestor, 'A premise.', header.replace('\n', '\r\n'), proposal, True),
                    ('base English changed', ancestor, 'New premise.', header, proposal, False),
                    ('base terminology changed', ancestor, 'A premise.', header, proposal, False),
                    ('term header changed', ancestor, 'A premise.', header.replace(header.splitlines()[1],
                     '-- Terminology SHA-256: ' + '0'*64), proposal, False),
                    ('oversize', ancestor, 'A premise.', header, proposal + ' '*300000, False),
                    ('conflicting glossary', proposal.replace('전제', '충돌'), 'A premise.', header, proposal, False)):
                vocab.write_text(base_terms)
                source.write_text(english)
                (data / 'term-evidence.json').write_text('{"premise":{"forbidden":["x"]}}' if label == 'base terminology changed' else '{}')
                writes.clear()
                with self.subTest(case=label), patch.object(intake, 'ROOT', data), patch.object(intake, 'chapter_paths', return_value=(source, None)), patch.object(
                        merge, 'pages', side_effect=[[pr], [], files, [status]]), patch.object(merge, 'owner_approved', return_value=True), patch.object(
                        intake, 'api', side_effect=response), patch.object(merge, 'api', side_effect=response), patch.object(subprocess, 'run', side_effect=capture):
                    self.assertEqual(merge.merge_one(), expected)
                    self.assertEqual(bool(writes), expected)

    def test_bot_verification_wakes_merge_after_status(self):
        job = workflow('reader-feedback-followup.yml')['jobs'].get('wake_merge', {})
        self.assertEqual(job.get('needs'), 'status')
        self.assertIn("github.actor == 'github-actions[bot]'", job['if'])
        self.assertEqual(job['permissions'], {'actions': 'write'})
        self.assertIn('always()', job['if'])
        self.assertIn("needs.status.result == 'success'", job['if'])
        self.assertIn('workflow_dispatch', workflow('translation-merge.yml')['on'])
        with TemporaryDirectory() as tmp:
            gh = Path(tmp, 'gh')
            gh.write_text('#!/bin/sh\nprintf "%s\n" "$@" > "$SAVED_ARGS"\n')
            gh.chmod(0o755)
            args = Path(tmp, 'args')
            subprocess.run(['bash', '-ec', job['steps'][0]['run']], check=True, env=dict(
                os.environ, PATH=tmp + os.pathsep + os.environ['PATH'], SAVED_ARGS=str(args), GITHUB_REPOSITORY=merge.REPO))
            self.assertEqual(args.read_text().splitlines(), ['workflow', 'run', 'translation-merge.yml', '--repo', merge.REPO, '--ref', reconcile.BASE])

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
        for mode, recent, expected in [('manual', [run], []), ('auto', [model, run], []), ('auto', [dict(run, head_sha='old')], []),
                                      ('auto', [dict(run, actor={'login': 'editor'})], []), ('auto', [dict(run, event='pull_request')], []),
                                      ('auto', [dict(run, created_at='2000-01-01T00:00:00Z')], []),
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
        with patch.object(reconcile, 'published_head', return_value='old'), patch.object(reconcile, 'api', return_value={'files': [{'filename': 'verso/Main.lean'}]}):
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
        def history(path):
            page = int(path.split('&page=')[1])
            self.assertIn(page, (1, 2))
            return {'workflow_runs': [run] * 50 if page == 1 else [failed]}
        with patch.object(capacity, 'api', side_effect=history), patch.object(
                capacity, 'infra_start_failure', return_value=False):
            self.assertIn('failed-run', capacity.hold_reason('maintenance-triage', {'HAS_KEY': 'true', 'GITHUB_SHA': 'head'}, now) or '')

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

    def test_translation_bot_is_explicitly_admitted_without_relaxing_roles(self):
        lock = workflow(reconcile.TRANSLATE)
        membership = next(s for s in lock['jobs']['pre_activation']['steps'] if s.get('id') == 'check_membership')
        self.assertEqual(membership['env'].get('GH_AW_ALLOWED_BOTS'), 'github-actions[bot]')
        self.assertEqual(membership['env']['GH_AW_REQUIRED_ROLES'], 'admin,maintainer,write')
        self.assertIn('is_team_member', lock['jobs']['pre_activation']['outputs']['activated'])

    def test_recovery_attempts_are_bounded(self):
        now = datetime.now(timezone.utc)
        old = '2020-01-01T00:00:00Z'
        head = {'sha': 'base', 'commit': {'committer': {'date': old}}}
        run = {'head_sha': 'base', 'conclusion': 'failure', 'status': 'completed', 'event': 'workflow_dispatch',
               'actor': {'login': 'github-actions[bot]'}, 'display_title': 'Recover missing textbook verification', 'created_at': old}
        pr = {'number': 70, 'title': '[Korean translation] 2', 'updated_at': old, 'user': run['actor'],
              'head': {'sha': 'chapter', 'repo': {'full_name': merge.REPO}}, 'base': {'ref': reconcile.BASE, 'sha': 'base'}}
        with patch.object(reconcile, 'api', return_value={'files': [{'filename': 'verso/test'}], 'statuses': []}), patch.object(
                reconcile, 'published_head', return_value='previous'):
            for count in range(5):
                self.assertEqual(reconcile.needs_pages(head, [run]*count, now), count < 3)
                self.assertEqual(reconcile.needs_followup([pr], [run]*count, now, 'base'), count < 3)

    def test_missing_pending_run_and_unrelated_api_outage(self):
        pending = {'state': 'pending', 'target_url': f'https://github.com/{merge.REPO}/actions/runs/123'}
        missing = subprocess.CalledProcessError(1, 'gh', stderr='gh: Not Found (HTTP 404)')
        with patch.object(feedback, 'api', side_effect=missing):
            self.assertTrue(feedback.needs_book_check(pending))
        head = {'sha': 'head', 'commit': {'committer': {'date': '2020-01-01T00:00:00Z'}}}
        with patch.object(reconcile, 'api', return_value=head), patch.object(reconcile, 'pages', return_value=[]), patch.object(
                reconcile, 'history', return_value=[]), patch.object(reconcile, 'needs_translation', side_effect=missing), patch.object(
                reconcile, 'needs_pages', return_value=True), patch.object(reconcile, 'execute') as execute:
            with self.assertRaises((RuntimeError, subprocess.CalledProcessError)):
                reconcile.main()
            execute.assert_called_once_with('pages.yml', {})

    def test_approved_verified_translation_recovers_missing_merge(self):
        # GET both endpoints at PR #70 head. The combined status omits creator.
        fixture = json.loads((ROOT / 'tests/fixtures/pr70-425ef237-status.json').read_text())
        combined, statuses = fixture['combined'], fixture['statuses']
        self.assertNotIn('creator', combined['statuses'][0])
        sha = combined['sha']
        success, pending = statuses
        updated = success['created_at']
        pr = {'draft': False, 'number': 70, 'title': '[Korean translation] 2', 'updated_at': updated,
              'user': {'login': 'github-actions[bot]'}, 'head': {'sha': sha, 'repo': {'full_name': merge.REPO}},
              'base': {'sha': 'pr-base', 'ref': reconcile.BASE}}
        head = {'sha': 'base', 'commit': {'committer': {'date': updated}}}
        review = {'user': {'type': 'User', 'login': 'Maokami'}, 'state': 'APPROVED', 'commit_id': sha, 'submitted_at': updated}
        receipt = {'event': 'workflow_dispatch', 'actor': pr['user'], 'head_sha': 'base', 'status': 'completed', 'created_at': updated}
        now = datetime.fromisoformat(updated.replace('Z', '+00:00')) + timedelta(hours=1)
        cases = [
            ('real list', pr, statuses, [review], [], True),
            ('latest pending', pr, [pending, success], [review], [], False),
            ('missing', pr, [], [review], [], False),
            ('untrusted', pr, [dict(success, creator={'login': 'reader'})], [review], [], False),
            ('null PR author', dict(pr, user=None), statuses, [review], [], False),
            ('null status author', pr, [dict(success, creator=None)], [review], [], False),
            ('null review author', pr, statuses, [dict(review, user=None)], [], False),
            ('other null review', pr, statuses, [dict(review, user=None), review], [], True),
            ('old approval', pr, statuses, [dict(review, commit_id='old')], [], False),
            ('draft', dict(pr, draft=True), statuses, [review], [], False),
            ('other bot PR', dict(pr, title='[Reader feedback]'), statuses, [review], [], False),
            ('three requests', pr, statuses, [review], [receipt] * 3, False),
            ('human dispatches', pr, statuses, [review], [dict(receipt, actor={'login': 'Maokami'})] * 3, True),
            ('previous base', pr, statuses, [review], [dict(receipt, head_sha='old')] * 3, True),
            ('before approval', pr, statuses, [dict(review, submitted_at='2026-12-02T20:00:00Z')], [receipt] * 3, True),
            ('before status', pr, statuses, [dict(review, submitted_at=pending['created_at'])],
             [dict(receipt, created_at=pending['created_at'])] * 3, True),
            ('in progress', pr, statuses, [review], [dict(receipt, status='in_progress')], False),
            ('recent request', pr, statuses, [review], [dict(receipt, created_at=now.isoformat())], False),
        ]
        def api(path):
            if path.endswith('/status'):
                return combined
            self.assertTrue(path.endswith('/commits/' + reconcile.BASE))
            return head
        def pages(path):
            if path.endswith('/unreadable/statuses'):
                return None
            if path.endswith('/statuses'):
                self.assertTrue(path.endswith(f'/commits/{sha}/statuses'))
                return listed
            if path.endswith('/reviews'):
                return reviews
            self.assertIn('/pulls?', path)
            return [opened]
        for label, opened, listed, reviews, runs, expected in cases:
            with self.subTest(case=label), patch.object(reconcile, 'api', side_effect=api), patch.object(
                    reconcile, 'pages', side_effect=pages), patch.object(reconcile, 'datetime', wraps=datetime) as clock, patch.object(
                    reconcile, 'history', side_effect=lambda wf, *args: runs if wf == reconcile.MERGE else []), patch.object(
                    reconcile, 'needs_pages', return_value=True), patch.object(reconcile, 'needs_translation', return_value=False), patch.object(
                    reconcile, 'execute') as execute, patch.dict(os.environ, {'RECONCILE_DRY_RUN': 'false'}):
                clock.now.return_value = now
                reconcile.main()
                self.assertEqual([call.args for call in execute.call_args_list],
                                 [('pages.yml', {})] + ([(reconcile.MERGE, {})] if expected else []))

        listed, reviews = statuses, [review]
        for broken, label in [(dict(pr, number=71, head=dict(pr['head'], sha='unreadable')), 'Merge PR #71'),
                              (dict(pr, number=71, updated_at=None), 'Open PR #71')]:
            def mixed_pages(path):
                return [broken, pr] if '/pulls?' in path else pages(path)
            with self.subTest(error=label), patch.object(reconcile, 'pages', side_effect=mixed_pages), patch.object(
                    reconcile, 'api', side_effect=api), patch.object(reconcile, 'needs_pages', return_value=True), patch.object(
                    reconcile, 'needs_translation', return_value=False), patch.object(reconcile, 'history', return_value=[]), patch.object(
                    reconcile, 'execute') as execute, patch.dict(os.environ, {'RECONCILE_DRY_RUN': 'false'}):
                with self.assertRaisesRegex(RuntimeError, label):
                    reconcile.main()
                self.assertEqual([call.args for call in execute.call_args_list], [('pages.yml', {}), (reconcile.MERGE, {})])

    def test_followup_cap_uses_current_tip_after_base_advances(self):
        old = '2020-01-01T00:00:00Z'
        head = {'sha': 'tip', 'commit': {'committer': {'date': old}}}
        pr = {'draft': True, 'number': 70, 'title': '[Korean translation] 2', 'updated_at': old,
              'user': {'login': 'github-actions[bot]'}, 'head': {'sha': 'chapter', 'repo': {'full_name': merge.REPO}},
              'base': {'ref': reconcile.BASE, 'sha': 'previous'}}
        receipt = {'event': 'workflow_dispatch', 'actor': pr['user'], 'status': 'completed', 'conclusion': 'failure',
                   'display_title': reconcile.RECOVERY_TITLE, 'created_at': old}
        for sha, expected in [('tip', []), ('previous', [(reconcile.FOLLOWUP, {'retry_failed': 'false'})])]:
            with self.subTest(sha=sha), patch.object(reconcile, 'api', side_effect=lambda path: {
                    'statuses': []} if path.endswith('/status') else head), patch.object(reconcile, 'pages', return_value=[pr]), patch.object(
                    reconcile, 'history', side_effect=lambda wf, *args: [dict(receipt, head_sha=sha)]*3 if wf == reconcile.FOLLOWUP else []), patch.object(
                    reconcile, 'needs_pages', return_value=False), patch.object(reconcile, 'needs_translation', return_value=False):
                self.assertEqual(list(reconcile.plan()), expected)

    def test_untrusted_or_multi_chapter_term_pr_skips_calculation(self):
        files = [{'filename': 'verso/PLBook/Translations/Ch01.lean', 'sha': 'chapter', 'status': 'modified'},
                 {'filename': 'verso/term-evidence.json', 'status': 'modified'}]
        pr = {'number': 70, 'title': '[Korean translation] 1', 'user': {'login': 'github-actions[bot]'},
              'head': {'sha': 'head', 'repo': {'full_name': merge.REPO}}, 'base': {'ref': reconcile.BASE}}
        for candidate, changes in [(dict(pr, user={'login':'reader'}), files), (pr, files + [
                dict(files[0], filename='verso/PLBook/Translations/Ch02.lean')])]:
            with patch.object(intake, 'api') as read, patch.object(subprocess, 'run') as run:
                self.assertEqual(intake.fingerprint(changes, candidate), 'unknown')
                read.assert_not_called()
                run.assert_not_called()

    def test_term_budget_rejects_oversize_and_bounds_calculator_time(self):
        chapter = {'filename': 'verso/PLBook/Translations/Ch03.lean', 'sha': 'chapter', 'status': 'added'}
        files = [chapter, {'filename': 'verso/PLBook/Glossary.lean', 'status': 'modified', 'sha': 'terms'}]
        pr = {'number': 49, 'title': '[Korean translation] Test', 'user': {'login': 'github-actions[bot]'}, 'base': {'ref': reconcile.BASE},
              'head': {'sha': 'prhead', 'repo': {'full_name': merge.REPO}}}
        h = '-- English SHA-256: ' + '0'*64 + '\n-- Terminology SHA-256: ' + '1'*64 + '\n'
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / 'PLBook').mkdir()
        (root / 'translation.py').touch()
        (root / 'PLBook/Glossary.lean').write_text('terms')
        (root / 'PLBook/Ch03.lean').write_text('English')
        (root / 'term-evidence.json').write_text('{}')
        def response(path):
            if '/commits/' in path:
                return {'sha': 'preview', 'parents': [{'sha': 'base'}, {'sha': 'prhead'}]}
            if '/compare/' in path:
                return {'merge_base_commit': {'sha': 'ancestor'}}
            raw = h if 'chapter' in path or 'Translations/' in path else (
                (root / 'term-evidence.json').read_text() if 'term-evidence.json' in path else (root / 'PLBook/Glossary.lean').read_text())
            size = reported if 'Glossary.lean' in path else len(raw.encode())
            return {'content': base64.b64encode(raw.encode()).decode(), 'encoding': 'base64', 'size': size}
        for reported in (2**20, 56000):
            calls = []
            def run(cmd, **kw):
                if cmd[0] == 'git':
                    return 'base' if 'rev-parse' in cmd else ''
                calls.append(kw.get('timeout'))
                raise subprocess.TimeoutExpired(cmd, 10)
            with self.subTest(size=reported), patch.object(intake, 'ROOT', root), patch.object(
                    intake, 'chapter_paths', return_value=(root / 'PLBook/Ch03.lean', None)), patch.object(
                    intake, 'api', side_effect=response), patch.object(subprocess, 'check_output', side_effect=run):
                self.assertEqual(intake.fingerprint(files, pr), 'unknown')
                self.assertEqual(calls, [] if reported == 2**20 else [10])

    def test_rollback_is_visible_and_cancelled_intake_does_not_count_as_work(self):
        now = datetime.now(timezone.utc)
        old = '2020-01-01T00:00:00Z'
        head = {'sha': 'base', 'commit': {'committer': {'date': old}}}
        receipt = {'head_sha': 'base', 'actor': {'login': 'github-actions[bot]'}, 'event': 'workflow_dispatch',
                   'status': 'completed', 'conclusion': 'success', 'updated_at': old, 'created_at': old}
        with patch.object(reconcile, 'api', return_value={'files': [{'filename': 'verso/chapter'}]}), patch.object(
                reconcile, 'published_head', return_value='rolled-back'):
            self.assertTrue(reconcile.needs_pages(head, [receipt], now))
        with patch.object(reconcile, 'queue', return_value=[2]), patch.object(reconcile, 'iter_pages', return_value=[]):
            cancelled = dict(receipt, conclusion='cancelled')
            self.assertTrue(reconcile.needs_translation(head, [], [cancelled]))
            self.assertFalse(reconcile.needs_translation(head, [], [cancelled]*3))

    def test_publish_only_dispatch_cannot_issue_verification_receipt(self):
        title = workflow(reconcile.FOLLOWUP)['run-name']
        self.assertIn("github.actor == 'github-actions[bot]'", title)
        self.assertIn("!github.event.inputs.published_sha", title)
        self.assertIn("github.event.inputs.retry_failed == 'false'", title)

    def test_reader_dispatch_with_null_inputs_and_no_open_prs(self):
        with TemporaryDirectory() as tmp:
            event, output = Path(tmp)/'event', Path(tmp)/'out'
            event.write_text(json.dumps({'inputs': None}))
            with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_EVENT_PATH': str(event), 'GITHUB_OUTPUT': str(output)}), patch.object(
                    feedback, 'pages', return_value=[]):
                feedback.main()
                self.assertIn('has_prs=false', output.read_text())

    def test_failure_reading_one_head_does_not_hide_second_pr(self):
        now = datetime.now(timezone.utc)
        updated = (now - timedelta(hours=1)).isoformat()
        first = {'number': 71, 'title': '[Korean translation] A', 'updated_at': updated, 'user': {'login': 'github-actions[bot]'},
                 'base': {'ref': reconcile.BASE, 'sha': 'base'}, 'head': {'sha': 'first', 'repo': {'full_name': merge.REPO}}}
        second = dict(first, number=72, head=dict(first['head'], sha='second'))
        errors = []
        failure = subprocess.CalledProcessError(1, 'gh', stderr='HTTP 403')
        with patch.object(reconcile, 'api', side_effect=[failure, {'statuses': []}]):
            self.assertTrue(reconcile.needs_followup([first, second], [], now, 'base', errors))
            self.assertEqual(errors, ['Followup PR #71'])
