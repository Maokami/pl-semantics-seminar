import base64
import json
import os
import subprocess
import sys
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import feedback_actions as actions
import reader_feedback as feedback


MANAGED = '<!-- reader-closes:managed -->'
START = '<!-- reader-closes:start -->'
END = '<!-- reader-closes:end -->'


class ClosingIssuesTests(unittest.TestCase):
    def setUp(self):
        fixture = json.loads((Path(__file__).parent / 'fixtures/reader-feedback-pr-85.json').read_text())
        self.pr = fixture['pull']
        self.files = fixture['files']
        self.record = fixture['record']
        self.blobs = {self.files[0]['sha']: self.record}
        self.original = self.pr['body'].removeprefix('Closes #82\n\n')
        self.pr['body'] = self.original
        self.api_root = f'repos/{feedback.REPO}'
        self.patches = []
        self.current_pull = None
        stack = ExitStack()
        self.addCleanup(stack.close)
        directory = Path(stack.enter_context(TemporaryDirectory()))
        self.event = directory / 'event.json'
        stack.enter_context(patch.dict(os.environ, {
            'GITHUB_EVENT_PATH': str(self.event), 'GITHUB_OUTPUT': str(directory / 'output'),
        }))
        stack.enter_context(patch.object(feedback, 'api', side_effect=self.api))
        stack.enter_context(patch.object(actions, 'api', side_effect=self.api))
        stack.enter_context(patch.object(actions, 'notify_discussion'))
        stack.enter_context(patch.object(actions.subprocess, 'run', side_effect=self.patch_pr))

    def api(self, path):
        self.assertTrue(path.startswith(self.api_root + '/'), path)
        route = path.removeprefix(self.api_root + '/').split('?')[0]
        if route == 'pulls':
            return [dict(self.pr)]
        if route == 'pulls/85':
            return dict(self.current_pull or self.pr)
        if route == 'pulls/85/files':
            return self.files
        if route.startswith('git/blobs/'):
            content = json.dumps(self.blobs[route.split('/')[-1]]).encode()
            return {'encoding': 'base64', 'size': len(content), 'content': base64.b64encode(content)}
        if route == 'issues':
            return []  # No failed creation fallback from gh-aw.
        if route.startswith('issues/') and route.endswith('/comments'):
            number = route.split('/')[1]
            record = next(r for r in self.blobs.values() if r['source_url'].endswith('/issues/' + number))
            body = actions.notification(self.pr, record=record)
            return [{'id': 1, 'user': {'login': 'github-actions[bot]'}, 'body': body}]
        if route == 'issues/82':
            return {'state': 'closed', 'labels': [{'name': actions.CLOSE_LABEL}]}
        if route == f'commits/{self.pr["head"]["sha"]}/status':
            return {'statuses': [{'context': actions.CONTEXT, 'state': 'success'}]}
        self.fail(f'Unexpected API request: {path}')

    def patch_pr(self, command, *, input, text, check, capture_output):
        self.assertEqual(command, [
            'gh', 'api', self.api_root + '/pulls/85', '--method', 'PATCH', '--input', '-',
        ])
        body = json.loads(input)['body']
        self.patches.append(body)
        self.pr['body'] = body  # Replay the new body on the next API read.
        return subprocess.CompletedProcess(command, 0)

    def run_plan(self, *, synchronize=False):
        name = 'pull_request_target' if synchronize else 'workflow_run'
        event = ({'number': 85, 'action': 'synchronize'} if synchronize
                 else {'workflow_run': {'name': 'Continuous reader feedback'}})
        self.event.write_text(json.dumps(event))
        with patch.dict(os.environ, {'GITHUB_EVENT_NAME': name}):
            actions.main()

    def add_record(self, kind, number, disposition):
        key = f'{number:064x}'
        self.files.append({'filename': f'feedback/reviews/{key}.json', 'status': 'added', 'sha': key})
        self.blobs[key] = {
            'key': key, 'source_url': f'https://github.com/{feedback.REPO}/{kind}/{number}',
            'disposition': disposition,
        }

    def expected_body(self, *numbers):
        links = '\n'.join(f'Closes #{number}' for number in numbers)
        return f'{self.original}\n\n{MANAGED}\n\n{START}\n{links}\n{END}'

    def test_creates_one_block_for_pr_85_and_replay_is_idempotent(self):
        self.run_plan()
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_only_unique_change_issues_are_sorted_for_app_pr(self):
        self.pr['user']['login'] = 'maokami-pl-textbook[bot]'
        self.add_record('issues', 9, 'change')
        self.add_record('issues', 83, 'needs-discussion')
        self.add_record('issues', 84, 'no-change')
        self.add_record('discussions', 1, 'change')
        self.add_record('issues', 82, 'change')
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(9, 82)])

    def test_synchronize_updates_then_removes_block_when_records_change(self):
        self.add_record('issues', 9, 'change')
        self.run_plan()
        self.record['disposition'] = 'no-change'
        self.run_plan(synchronize=True)
        self.blobs[f'{9:064x}']['disposition'] = 'no-change'
        self.run_plan(synchronize=True)
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(9, 82), self.expected_body(9), self.original])
        self.record['disposition'] = 'change'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches[-1], self.expected_body(82))

    def test_does_not_duplicate_existing_keyword_in_original_pr_body(self):
        self.pr['body'] = 'Closes #82\n\n' + self.original
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_does_not_duplicate_case_insensitive_qualified_keyword_in_prose(self):
        self.pr['body'] = f'This FIXES: {feedback.REPO}#82.\n\n' + self.original
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_keyword_examples_in_comments_and_code_do_not_prevent_linking(self):
        self.original = '\n'.join([
            '<!-- Closes #82 -->', '`Closes #82`', '```text', 'Closes #82', '```', '',
        ])
        self.pr['body'] = self.original
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_creates_block_in_empty_body(self):
        self.pr['body'] = None
        self.run_plan()
        self.assertEqual(self.patches, [f'{MANAGED}\n\n{START}\nCloses #82\n{END}'])

    def test_does_not_overwrite_a_newer_body_or_use_records_from_an_old_head(self):
        for changes in ({'body': 'new text'}, {'head': {**self.pr['head'], 'sha': 'later'}},
                        {'state': 'closed'}, {'base': {**self.pr['base'], 'ref': 'elsewhere'}},
                        {'labels': []}):
            with self.subTest(changes=changes):
                self.current_pull = self.pr | changes
                self.run_plan()
                self.assertEqual(self.patches, [])

    def test_owner_can_remove_block_and_keep_the_management_marker(self):
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])
        self.pr['body'] = f'{self.original}\n\n{MANAGED}'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_owner_can_remove_all_closing_lines_in_the_block(self):
        self.run_plan()
        self.pr['body'] = f'{self.original}\n\n{MANAGED}\n\n{START}\n{END}'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_human_pr_is_not_edited(self):
        self.pr.update(user={'login': 'Maokami'}, author_association='OWNER')
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_other_base_is_not_edited(self):
        self.pr['base']['ref'] = 'another-branch'
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_fork_pr_is_not_edited(self):
        self.pr['head']['repo']['full_name'] = 'reader/fork'
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_unlabeled_pr_is_not_edited(self):
        self.pr['labels'] = []
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_closed_pr_is_not_edited(self):
        self.pr['state'] = 'closed'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [])

    def test_smoke_pr_without_review_records_is_not_edited(self):
        self.pr['title'] = '[Smoke test] verify PR creation'
        self.files = [{'filename': 'feedback/reviews/smoke-47044629798.json', 'status': 'added', 'sha': 'smoke'}]
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_already_closed_issue_stays_closed_after_publication(self):
        actions.close_published_issue({'merged_at': '2026-12-03'}, 82, [self.record])
        self.assertEqual(self.patches, [])
        text = actions.notification(self.pr, published=True,
                                    record={'kind': 'issue', 'disposition': 'change'}, revision='a' * 40)
        self.assertIn('병합할 때 닫힙니다', text)
        self.assertIn('아직 열린 Issue', text)
