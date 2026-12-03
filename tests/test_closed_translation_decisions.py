import base64
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import maintenance_status as status
import translation_intake as intake

# REST responses projected onto the fields intake reads, with only the file headers.
REPLAY = json.loads((ROOT / 'tests/fixtures/closed-translation-prs.json').read_text())
PR75_STAMPS = ('79cee8f2a3791a56d0bb140b9c7fcc123a9858622a31c9d49023b99965ceaeca',
               'c44dd512a02e2a93f15463fc315cfe6de1a24fca9d6721bdf69206f476d97686')
PR75_KEY = '146081b751d9b8824de3963571bb78c8b38cf5125b3c392cd350f5b83a0d1dc5'
PR70_STAMPS = ('779b417beeba5ffd206d466e4eda6d4fd18852cef88bf6c2f454c908b692a402',
               PR75_STAMPS[1])


class ClosedDecisionTests(unittest.TestCase):
    def setUp(self):
        self.replay = deepcopy(REPLAY)
        self.closed = [replay['pr'] for replay in self.replay.values()]
        self.opened = []
        self.fail_route = None
        self.calls = []
        self.chapter2 = intake.chapter_paths(2)[0].read_text()
        self.stamps = PR75_STAMPS
        self.original_stamps = intake.stamps
        for name, kwargs in [
            ('api', {'side_effect': self.api}),
            ('pages', {'side_effect': self.pages}),
            ('queue', {'return_value': [2, 3]}),
            ('stamps', {'side_effect': self.stamp_source}),
        ]:
            patcher = patch.object(intake, name, **kwargs)
            patcher.start()
            self.addCleanup(patcher.stop)

    def stamp_source(self, source):
        return self.stamps if source == self.chapter2 else self.original_stamps(source)

    def pages(self, path):
        if 'state=open' in path:
            return self.opened if '/pulls?' in path else []
        return self.api(path)

    def api(self, path):
        route = path.removeprefix(f'repos/{intake.REPO}/')
        self.calls.append(route)
        if self.fail_route and route.startswith(self.fail_route):
            raise subprocess.CalledProcessError(1, ['gh', 'api', path])
        if route == 'pulls?state=closed&base=curriculum-v1.2&sort=updated&direction=desc&per_page=30':
            return self.closed
        for n, replay in self.replay.items():
            if route == f'issues/{n}/events?per_page=100':
                return replay['events']
            if route in (f'pulls/{n}/files', f'pulls/{n}/files?per_page=100'):
                return replay['files']
            filename = 'verso/PLBook/Translations/Ch02.lean'
            head = replay['pr']['head']['sha']
            if route == f'contents/{filename}?ref={head}':
                return replay['content']
        self.fail(f'unexpected API route: {route}')

    def selected(self):
        return intake.select()[0]

    def test_owner_closed_real_bot_proposal_is_not_regenerated(self):
        self.replay['75']['events'].append({
            'event': 'labeled', 'created_at': '2026-12-03T04:34:00Z',
            'actor': {'login': 'github-actions[bot]', 'type': 'Bot'},
        })
        self.assertEqual(self.selected()[0], 3)
        self.assertEqual(status.queue_hold_reason([2], None, []), '선택할 장 없음')

    def test_automation_closed_proposal_does_not_block_even_if_key_matches(self):
        events = self.replay['75']['events']
        events.insert(0, dict(events[0], created_at='2026-12-03T04:32:00Z'))
        events[-1]['actor'] = {'login': 'github-actions[bot]', 'type': 'Bot'}
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_missing_actor_or_close_by_another_user_is_not_an_owner_decision(self):
        for actor in [None, {'login': 'another-reviewer', 'type': 'User'}]:
            with self.subTest(actor=actor):
                self.replay['75']['events'][0]['actor'] = actor
                self.assertEqual(self.selected(), (2, PR75_KEY))
        self.replay['75']['events'].clear()
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_merged_proposal_does_not_block_even_if_owner_closed_it(self):
        self.replay['70']['events'][-1]['actor'] = self.replay['75']['events'][0]['actor']
        self.stamps = PR70_STAMPS
        self.assertEqual(self.selected()[0], 2)

    def test_reopened_proposal_has_no_closed_decision_and_holds_as_an_open_pr(self):
        pr = self.replay['75']['pr']
        self.closed.remove(pr)
        pr.update(state='open', closed_at=None)
        self.opened.append(pr)
        self.assertEqual(next(intake.available_chapters([2])), (2, PR75_KEY))
        with patch.object(intake, 'fingerprint', return_value='current'):
            self.assertIsNone(self.selected())

    def test_closed_human_proposal_does_not_make_a_translation_decision(self):
        self.replay['75']['pr']['user'] = self.replay['75']['events'][0]['actor']
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_source_or_terminology_change_allows_a_new_proposal(self):
        for stamps in [(PR70_STAMPS[0], PR75_STAMPS[1]), (PR75_STAMPS[0], '0' * 64)]:
            with self.subTest(stamps=stamps):
                self.stamps = stamps
                self.assertEqual(self.selected()[0], 2)

    def test_lookup_failures_leave_the_chapter_available(self):
        for route in ('pulls?state=closed', 'issues/75/events', 'pulls/75/files', 'contents/'):
            with self.subTest(route=route):
                self.fail_route = route
                self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_legacy_marker_still_counts_if_the_file_cannot_be_read(self):
        self.replay['75']['pr']['body'] += f'\n<!-- translation: {PR75_KEY} -->'
        self.fail_route = 'pulls/75/files'
        self.assertEqual(self.selected()[0], 3)
        self.fail_route = None
        self.assertEqual(self.selected()[0], 3)

    def test_missing_header_is_not_a_decision(self):
        self.replay['75']['content']['content'] = base64.b64encode(b'import PLBook.Disclosure\n').decode()
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_non_chapter_and_removed_files_are_not_read(self):
        files = self.replay['75']['files']
        files[0]['status'] = 'removed'
        files.append(dict(files[0], filename='verso/PLBook/Glossary.lean', status='modified'))
        self.assertEqual(self.selected(), (2, PR75_KEY))
        self.assertFalse(any(route.startswith('contents/') for route in self.calls))

    def test_empty_queue_does_not_read_closed_history(self):
        self.assertEqual(list(intake.available_chapters([])), [])
        self.assertEqual(self.calls, [])
