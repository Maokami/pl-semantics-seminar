from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'verso'), str(ROOT / 'scripts')]
import translation
import translation_intake as intake


class TranslationTests(unittest.TestCase):
    def test_same_math_can_move_within_but_not_between_paragraphs(self):
        translation.check_pair('Evaluate $`x` at $`s`.', '$`s`에서 $`x`를 평가한다.')
        with self.assertRaisesRegex(ValueError, 'formula'):
            translation.check_pair('Read $`x`.\n\nRead $`y`.', '$`y`를 읽는다.\n\n$`x`를 읽는다.')

    def test_paragraphs_destinations_identifiers_and_spelling(self):
        for en, ko in [
            ('Read.\n\nProve.', '읽어라.'),
            ('[Result](chapter-02/#a)', '[결과](chapter-02/#b)'),
            ('*Theorem 1.3.*', '*정리 1.4.*'),
            ('*Structural induction* gives the claim.', '*구조 귀납법*을 쓴다.'),
            ('*Structural induction* gives the claim.', '*귀납*을 쓴다.'),
            ('Do the exercise.', 'Do the exercise.'),
        ]:
            with self.subTest(en=en), self.assertRaises(ValueError):
                translation.check_pair(en, ko)

    def test_source_and_relevant_term_changes_invalidate_independently(self):
        src = 'By structural induction.'
        initial = translation.stamps(src)
        self.assertNotEqual(initial[0], translation.stamps(src + ' Hence.')[0])
        records = translation.terms()
        with patch.dict(records['structural induction'], ko='새 표기'):
            self.assertNotEqual(initial[1], translation.stamps(src)[1])
        with patch.dict(records['free variable'], ko='새 표기'):
            self.assertEqual(initial, translation.stamps(src))

    def test_human_translation_pr_holds_queue(self):
        def pages(url):
            if 'issues?' in url:
                return []
            if '/files' in url:
                return [{'filename': 'verso/PLBook/Translations/Ch02.lean'}]
            return [{'number': 10, 'html_url': 'pr/10'}]
        with patch.object(intake, 'pages', pages), patch.object(intake, 'queue', return_value=[2]):
            self.assertEqual(intake.select(), (None, 'Translation review in progress: pr/10'))

    def test_closed_bot_proposal_is_not_regenerated(self):
        key = translation.digest(':'.join(translation.stamps(translation.chapter_paths(2)[0].read_text())))
        pr = {'title': '[Korean translation] 02', 'user': {'login': 'github-actions[bot]'},
              'head': {'repo': {'full_name': intake.REPO}}, 'base': {'ref': 'curriculum-v1.2'},
              'merged_at': None, 'body': f'<!-- translation: {key} -->'}
        with patch.object(intake, 'pages', lambda u: [pr] if 'state=closed' in u else []), \
                patch.object(intake, 'queue', return_value=[2, 3]):
            self.assertEqual(intake.select()[0][0], 3)
