from contextlib import ExitStack, redirect_stdout
from datetime import datetime, timedelta, timezone
from io import StringIO
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import automation_reconcile as reconcile
import translation_intake as intake

BOT = {'login': 'github-actions[bot]'}
HUMAN = {'login': 'Maokami'}


class QueueTests(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        directory = Path(stack.enter_context(TemporaryDirectory()))
        self.output = directory / 'output'
        self.summary = directory / 'summary'
        self.output.touch()
        stack.enter_context(patch.dict(os.environ, GITHUB_OUTPUT=str(self.output),
                                      GITHUB_STEP_SUMMARY=str(self.summary), GITHUB_RUN_ID='1234'))
        stack.enter_context(redirect_stdout(StringIO()))
        self.pr = {'number': 75, 'draft': True, 'user': BOT, 'html_url': 'pr/75',
                   'head': {'sha': '10c8387', 'repo': {'full_name': intake.REPO}},
                   'base': {'ref': 'curriculum-v1.2'}, 'title': '[Korean translation] chapter 2',
                   'merged_at': None, 'body': ''}
        self.key = intake.digest(':'.join(intake.stamps(intake.chapter_paths(1)[0].read_text())))
        self.open = [self.pr]
        self.closed = []
        self.history = []
        self.data = {'pulls/75/files': [{'filename': 'verso/PLBook/Translations/Ch02.lean'}],
                     'pulls/75/commits': [{'author': BOT, 'committer': {'login': 'web-flow'}}],
                     'pulls/75/reviews': [], 'pulls/75/comments': [], 'issues/75/comments': [],
                     'issues/75/events': [{'actor': HUMAN, 'event': 'mentioned'}]}
        self.writes = []
        self.fail_close = False
        self.queue = stack.enter_context(patch.object(intake, 'queue', return_value=[1, 2, 3]))
        self.fp = stack.enter_context(patch.object(intake, 'fingerprint', return_value='stale'))
        stack.enter_context(patch.object(intake, 'pages', side_effect=self.pages))
        stack.enter_context(patch.object(reconcile, 'translation_files', side_effect=intake.translation_files))
        stack.enter_context(patch.object(intake, 'api', side_effect=self.post))
        stack.enter_context(patch.object(intake.subprocess, 'run', side_effect=self.close))

    def pages(self, path):
        route = path.split(f'repos/{intake.REPO}/')[1]
        if route == 'issues?state=open':
            return []
        if route.startswith('pulls?state='):
            return self.open if 'state=open' in route else self.closed
        if route.startswith('issues/comments?since='):
            return self.history
        value = self.data[route]
        if isinstance(value, Exception):
            raise value
        return value

    def post(self, path, payload):
        self.assertEqual(path, f'repos/{intake.REPO}/issues/75/comments')
        self.data['issues/75/comments'].append(dict(payload, user=BOT))
        self.writes.append('comment')

    def close(self, cmd, **kwargs):
        self.assertIn('PATCH', cmd)
        self.assertIn(f'repos/{intake.REPO}/pulls/75', cmd)
        self.assertIn('state=closed', cmd)
        if self.fail_close:
            raise subprocess.CalledProcessError(1, cmd)
        self.closed.append(self.open.pop())
        self.writes.append('close')

    def test_pr75_stale_bot_pr_is_superseded(self):
        intake.main()
        self.assertEqual(self.output.read_text(), f'chapter=01\nkey={self.key}\n')
        self.assertEqual(self.writes, ['comment', 'close'])
        self.assertIn('<!-- translation-superseded: pr=75 -->', self.data['issues/75/comments'][0]['body'])

    def assert_waits(self, hold=None):
        intake.main()
        self.assertEqual(self.writes, [])
        self.assertIn(f'blocked_by=#{self.pr["number"]}\nstate={self.fp.return_value}\n', self.output.read_text())
        if hold:
            self.assertIn(f'hold={hold} ', self.summary.read_text().splitlines()[-1])

    def test_current_bot_pr_still_waits(self):
        self.fp.return_value = 'current'
        self.pr['number'] = 77
        self.data['pulls/77/files'] = self.data['pulls/75/files']
        self.assert_waits()

    def test_unknown_fingerprint_waits(self):
        self.fp.return_value = 'unknown'
        self.assert_waits()

    def test_human_protection_cases(self):
        for route, item, hold in [
                ('pulls/75/commits', {'author': author}, 'human-commit') for author in (HUMAN, None)
        ] + [('pulls/75/reviews', {'user': HUMAN, 'state': state}, 'human-review')
             for state in ('APPROVED', 'COMMENTED')] + [
                ('issues/75/comments', {'user': HUMAN, 'body': '/revise'}, 'human-comment'),
                ('pulls/75/comments', {'user': HUMAN}, 'human-comment')
        ] + [('issues/75/events', {'actor': HUMAN, 'event': event}, 'human-event')
             for event in ('reopened', 'ready_for_review', 'labeled')]:
            with self.subTest(route=route, item=item), patch.dict(self.data, {route: [item]}):
                self.assert_waits(hold)
        for route in self.data:
            if route.endswith('/files'):
                continue
            with self.subTest(failure=route), patch.dict(self.data, {route: ValueError()}):
                self.assert_waits('lookup-error')
        with patch.dict(self.pr, user=HUMAN):
            self.assert_waits('human-author')
        with patch.dict(self.pr, draft=False):
            self.assert_waits('ready')
        with patch.dict(self.data, {'pulls/75/commits': [{'author': BOT}] * 250}):
            self.assert_waits('lookup-error')

    def test_supersede_is_idempotent(self):
        self.fail_close = True
        with self.assertRaises(subprocess.CalledProcessError):
            intake.main()
        self.assertEqual(self.output.read_text(), '')
        self.fail_close = False
        intake.main()
        intake.main()
        self.assertEqual(self.writes, ['comment', 'close'])

    def marker(self, n, age=0, user=BOT):
        return {'user': user, 'body': f'<!-- translation-superseded: pr={n} -->',
                'issue_url': f'https://api.github.com/repos/{intake.REPO}/issues/{n}',
                'created_at': (datetime.now(timezone.utc) - timedelta(hours=age)).isoformat()}

    def test_bound_supersede_limit(self):
        self.history = [self.marker(n) for n in (70, 71, 72)]
        self.assert_waits('supersede-limit')
        self.history.pop()
        self.history.extend([self.marker(70), self.marker(75), self.marker(69, age=25), self.marker(68, user=HUMAN)])
        intake.main()
        self.assertEqual(self.writes, ['comment', 'close'])

    def test_recent_supersedes_counts_only_automation_markers(self):
        self.history = [self.marker(n) for n in (69, 69, 70, 71, 75)]
        self.history.extend([self.marker(1, user=HUMAN), self.marker(2, age=25),
                             dict(self.marker(3), body='ordinary automation comment'),
                             dict(self.marker(4), issue_url='https://api.github.com/issues/5')])
        self.assertEqual(intake.recent_supersedes([self.pr], datetime.now(timezone.utc)), 3)

    def test_no_close_without_replacement(self):
        self.queue.return_value = []
        intake.main()
        self.queue.return_value = [1]
        self.closed.append(dict(self.pr, body=f'<!-- translation: {self.key} -->'))
        intake.main()
        self.assertEqual(self.output.read_text(), '')
        self.assertEqual(self.writes, [])

    def test_r2_agrees_with_intake(self):
        with patch.object(reconcile, 'queue', return_value=[1]), patch.object(
                reconcile, 'input_fingerprint', side_effect=lambda sha: [sha]):
            for state, author, expected in [('stale', BOT, True), ('current', BOT, False), ('stale', HUMAN, False)]:
                with self.subTest(state=state, author=author), patch.dict(self.pr, user=author):
                    self.fp.return_value = state
                    self.assertEqual(reconcile.needs_translation({'sha': 'new'}, self.open, [{'head_sha': 'old'}]), expected)

    def test_lock_write_permissions(self):
        lock = yaml.safe_load((ROOT / '.github/workflows/korean-translation.lock.yml').read_text())
        writers = {job for job, spec in lock['jobs'].items() if spec.get('permissions', {}).get('pull-requests') == 'write'}
        self.assertEqual(writers, {'pre_activation', 'safe_outputs', 'conclusion'})
        self.assertNotEqual(lock.get('permissions', {}).get('pull-requests'), 'write')

    def test_dashboard_marks_hold(self):
        import maintenance_status as status
        pr = dict(self.pr, created_at='2026-12-03T00:00:00Z')
        with patch.object(status, 'pages', side_effect=lambda route: [pr] if '/pulls?' in route else []), patch.object(
                status, 'api', return_value=[]), patch.object(status, 'WORKFLOWS', ()), patch.object(
                status, 'head_checks', return_value=([], [])), patch.object(status, 'unanswered_questions', return_value=[]), patch.object(
                status, 'queue', return_value=[1]), patch.object(status, 'fingerprint', return_value='stale'):
            for user, phrase in [(BOT, '다음 번역 실행에서 교체'), (HUMAN, '자동 교체 보류 (human-author)')]:
                with self.subTest(user=user), patch.dict(pr, user=user):
                    self.assertIn(phrase, status.render(status.snapshot(), 'now'))

    def test_errors_hold_queue(self):
        self.fp.side_effect = OSError()
        self.fp.return_value = 'unknown'
        self.assert_waits()
        self.fp.side_effect = None
        self.fp.return_value = 'stale'
        with patch.object(intake, 'recent_supersedes', side_effect=ValueError()):
            self.assert_waits('lookup-error')

    def test_unrelated_pr_does_not_block(self):
        self.data['pulls/75/files'] = []
        intake.main()
        self.assertEqual(self.output.read_text(), f'chapter=01\nkey={self.key}\n')
        self.assertEqual(self.writes, [])


class DecisionLaws(unittest.TestCase):
    def test_decide_matches_reference_exhaustive(self):
        # The oracle classifies the raw inputs independently of production hold reasons.
        raw = list(product((False, True), (False, True), (1, 2), ('current', 'stale', 'unknown'),
                           ('', 'human-review', 'lookup-error')))
        for size in range(3):
            for rows in product(raw, repeat=size):
                prs = [dict(number=i, html_url=str(i)) for i in range(size)]
                facts = [(pr, state, intake.hold_reason(bot, draft, chapters, state, activity))
                         for pr, (bot, draft, chapters, state, activity) in zip(prs, rows)]
                protected = [pr for pr, row in zip(prs, rows) if row != (True, True, 1, 'stale', '')]
                for count in range(4):
                    opened = intake.open_decision(facts, count)
                    blocked = protected or (prs if size + count > 3 else [])
                    for pending, blocker, declined in product(([], [1, 2]), (None, 'issue'), ([], [1], [1, 2])):
                        available = [(n, str(n)) for n in pending if n not in declined]
                        selection, close, message = intake.decide(pending, blocker, opened, available)
                        expected = available[0] if available and not blocker and not blocked else None
                        self.assertEqual(selection, expected)
                        self.assertEqual(close, prs if expected else [])
                        if blocked and pending and not blocker:
                            first = blocked[0]['number']
                            self.assertIn(f'blocked_by=#{first} state={rows[first][3]}', message)

    def test_close_only_supersedable(self):
        for protected in ('current', 'unknown', 'human-event', 'lookup-error'):
            facts = [({}, 'stale', ''), ({}, 'stale', protected)]
            self.assertEqual(intake.open_decision(facts, 0)[1], [])

    def test_close_implies_select(self):
        pr = {'number': 75}
        for available in ([], [(2, 'key')]):
            selected, close, _ = intake.decide([2], None, (None, [pr]), available)
            self.assertEqual(bool(close), bool(selected))

    def test_compat_with_old_select(self):
        for state in ('current', 'unknown', 'stale'):
            pr = {'number': 77, 'html_url': 'pr/77'}
            selected, close, msg = intake.decide([1], None, ((pr, state, 'human-author'), []), [(1, 'key')])
            self.assertEqual((selected, close), (None, []))
            self.assertTrue(msg.endswith(f'blocked_by=#77 state={state}'))
