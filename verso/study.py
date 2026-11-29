"""Add chapter discussions to the rendered textbook."""
import html
import json
import re
from pathlib import Path
from urllib.parse import urlencode

ROOT = Path(__file__).resolve().parent
THREADS = json.loads((ROOT / "static/study-threads.json").read_text())
LAB_REVISION = "75e26a2974b0b802b4fd2b439cc790b4e14a26e0"
LAB_REPO = "https://github.com/Maokami/pl-semantics-labs"
REPO = "https://github.com/Maokami/pl-semantics-seminar"
# Each prompt exposes one premise at a time for use at the board.
PROOFS = {
    1: ("Derive the value of x + 4 when σ(x) = 3.",
        "Use the addition rule. What evidence does each operand need?",
        "Lookup gives σ ⊢ x ⇓ 3. The literal rule gives σ ⊢ 4 ⇓ 4.",
        "The addition rule yields σ ⊢ x + 4 ⇓ 7."),
    2: ("Derive x := 1; y := x + 3 from the all-zero state σ.",
        "Choose the state between the two commands.",
        "The first assignment yields μ = σ[x ↦ 1]. The second reads μ(x), so it yields τ = μ[y ↦ 4].",
        "Sequencing joins the two premises at μ to derive σ ⊢ (x := 1; y := x + 3) ⇓ τ."),
    3: ("Two runs of c; d start at σ and finish at τ and υ. Show τ = υ.",
        "Invert the second sequence derivation. Name the two intermediate states μ and ν.",
        "Apply the first induction hypothesis to the two runs of c from σ. It gives μ = ν.",
        "Substitute this equality. Both runs of d now start at the same state, so the second induction hypothesis gives τ = υ."),
}


KOREAN_PROOFS = {
    1: ("σ(x) = 3일 때 x + 4의 값을 유도하라.", "덧셈 규칙을 쓴다. 두 피연산자에 각각 어떤 근거가 필요한가?",
        "변수 공리로 σ ⊢ x ⇓ 3을, 리터럴 공리로 σ ⊢ 4 ⇓ 4를 얻는다.", "덧셈 규칙으로 σ ⊢ x + 4 ⇓ 7을 얻는다."),
    2: ("모든 값이 0인 상태 σ에서 x := 1; y := x + 3의 실행을 유도하라.", "두 명령 사이의 상태를 정하라.",
        "첫 대입은 μ = σ[x ↦ 1]을 준다. 둘째 대입은 μ(x)를 읽어 τ = μ[y ↦ 4]를 준다.",
        "순차 합성 규칙으로 중간 상태 μ에서 두 전제를 이어 σ ⊢ (x := 1; y := x + 3) ⇓ τ를 얻는다."),
    3: ("σ에서 시작한 c; d의 두 실행이 τ와 υ에서 끝났다. τ = υ임을 보여라.",
        "두 번째 순차 합성의 유도를 역전하라. 두 중간 상태를 μ와 ν라 하자.",
        "σ에서 시작한 c의 두 실행에 첫 귀납가정을 적용하면 μ = ν이다.",
        "이 등식으로 치환하면 d의 두 실행이 모두 μ에서 시작한다. 둘째 귀납가정으로 τ = υ를 얻는다."),
}


def board_exercise(number, page, korean=False):
    proofs = KOREAN_PROOFS if korean else PROOFS
    if number in proofs:
        question, *steps = proofs[number]
        labels = ("힌트", "전제", "결론") if korean else ("Hint", "Premises", "Conclusion")
        hints = zip(labels, steps)
    else:
        # Reuse the edited session card, including Verso's links and math markup.
        heading = '이번 시간에 다룰 내용.' if korean else 'In this session.'
        card = page.partition('<strong>' + heading + '</strong>')[2].partition('</ul>')[0]
        def card_item(label):
            match = re.search(r'<strong>' + re.escape(label) + r'</strong>\s*(.*?)</p>', card, re.S)
            if not match:
                raise ValueError(f"Session {number} is missing its {label} card entry")
            return match[1]
        question = card_item("칠판에서 풀 사례." if korean else "Board case.")
        hints = [("증명 개요 보기", card_item("증명 개요."))] if korean else [("Show proof outline", card_item("Proof outline."))]
    if number == 1 and korean:
        hints = [*hints, ("유도에서 계산으로", "각 전제의 귀납가정에서 eval(eᵢ, σ) = nᵢ를 얻는다. 덧셈 등식으로 n₁ + n₂를 얻는다."),
                 ("계산에서 유도로", "구조적 귀납법으로 각 피연산자의 계산 결과를 유도한다. 덧셈 규칙으로 두 트리를 잇는다.")]
    elif number == 1:
        hints = [*hints, ("From derivation to calculation",
                 "For each premise the induction hypothesis gives eval(eᵢ, σ) = nᵢ. The addition equation yields n₁ + n₂."),
                 ("From calculation to derivation",
                 "Structural induction supplies a derivation for each computed operand. Join the two trees with the addition rule.")]
    details = "".join(f'<details><summary>{label}</summary><p>{step}</p></details>' for label, step in hints)
    summary = '증명 직접 구성하기' if korean else 'Reconstruct the proof'
    return f'<details class="board" id="board-exercise"><summary>{summary}</summary><p>{question}</p>{details}</details>'


def chapter_tools(number, title, revision, page, reviews=''):
    tag = f"Session {number:02}"
    thread = THREADS.get(str(number))
    discussion = f"{REPO}/discussions/{thread}" if thread else f"{REPO}/discussions?{urlencode({'discussions_q': tag})}"
    ask = REPO + "/discussions/new?" + urlencode({"category": "q-a", "title": f"[{tag}] "})
    unanswered = REPO + "/discussions?" + urlencode({"discussions_q": f'category:"Q&A" is:unanswered "{tag}"'})
    issue_body = f"Chapter: {title}\nRevision: {revision}\n\nCurrent text or section:\n\nSuggested change and reason:\n"
    issue = REPO + "/issues/new?" + urlencode({"title": f"[{tag}] ", "template": "correction.md", "body": issue_body})
    node = lambda url: html.escape(url, quote=True)
    picker = '<p class="passage-help">Select text in the chapter to share it. <button type="button" class="passage-picker">Choose a passage</button> · <a href="https://github.com/Maokami/pl-semantics-seminar/blob/curriculum-v1.2/docs/reader-guide.ko.md" lang="ko">스터디 이용 안내</a></p>'
    questions = f"{REPO}/discussions?" + urlencode({"discussions_q": f'category:"Q&A" "{tag}"'})
    discussion_tools = f"""<div class="chapter-questions"><div class="questions-heading"><h3>Questions from readers</h3><button type="button" class="refresh-questions" aria-label="Refresh chapter questions" hidden>Refresh</button></div>
<div class="question-feed" aria-live="polite"></div>
<div class="study-actions"><a data-compose="question" href="{node(ask)}">Ask a question</a><a href="{node(questions)}">All chapter questions ↗</a></div></div>
<div class="comments" id="chapter-discussion" tabindex="-1">
<h3>Chapter discussion</h3>
<p class="discussion-help">Reply in English or Korean using your GitHub account. <a href="{node(discussion)}">View on GitHub ↗</a></p>
<div class="giscus"></div></div>"""
    prompt = board_exercise(number, page)
    lab = workbook_script = ""
    if number <= 3:
        workbook_script = '<script defer src="static/workbook.js"></script>'
        lab = f"""<div class="lean-lab" data-session="{number:02}" data-revision="{LAB_REVISION}">
<h3>Lean workbook</h3><p class="lab-instruction"></p>
<div class="lab-actions"><button class="lab-start" type="button" hidden>Open Lean editor</button>
<a href="https://codespaces.new/Maokami/pl-semantics-labs?quickstart=1">Open project workspace ↗</a></div>
<p class="lab-path"><a href="{LAB_REPO}/blob/{LAB_REVISION}/Exercises/Session{number:02}.lean"><code>Exercises/Session{number:02}.lean</code></a></p>
<p role="status" class="lab-status"></p></div>"""
    source = f"{REPO}/blob/{revision}/verso/PLBook/Ch{number:02}.lean"
    history = f"{REPO}/commits/{revision}/verso/PLBook/Ch{number:02}.lean"
    proposals = f"{REPO}/pulls?" + urlencode({"q": f'is:pr label:"reader proposal" "[Session {number:02}]"'})
    queue = f"{REPO}/pulls?" + urlencode({"q": 'is:pr is:open label:"reader proposal"'})
    corrections = f"{REPO}/issues?" + urlencode({"q": f'is:issue label:"textbook feedback" "[{tag}]"'})
    briefs = REPO + '/issues?' + urlencode({'q': f'is:issue label:"seminar agenda" "{tag}"'})
    return f"""<aside class="study" lang="en" data-session="{number:02}" data-thread="{thread or ''}" data-revision="{revision}" aria-label="Study together">
<div class="study-head"><h2 id="study-together" tabindex="-1">Study together</h2></div>
{picker}
{discussion_tools}
<div class="meeting-tools" aria-label="Seminar preparation">{prompt}{lab}
<details class="presenter"><summary>Prepare to present<small>Readings and meeting agenda</small></summary><div class="study-links"></div><p><a href="{node(unanswered)}">Unanswered questions</a> · <a href="{node(briefs)}">Meeting briefs</a></p></details></div>
<details class="saved" hidden><summary>Saved passages</summary><div></div></details>
<section class="feedback-progress" aria-label="Correction review status">
<h3>Corrections and review</h3>
<p>Questions stay open for answers. Maintainers review proposed corrections and publish accepted changes here.</p>
{reviews}
<div class="correction-feed" aria-live="polite"></div>
<p><a href="{node(proposals)}">Chapter review decisions</a> · <a href="{node(corrections)}">All chapter corrections</a></p>
<details><summary>How review works</summary><p>Suggest a correction with its section and reason. AI compares it with the current manuscript and prepares a proposal. The maintainer checks the changes and build result, then merges or closes the proposal. The original discussion links to the decision; a merged change appears after a successful textbook build.</p>
<p><a href="{node(queue)}">Maintainer review queue</a> · <a href="{REPO}/blob/curriculum-v1.2/docs/feedback-maintenance.ko.md" lang="ko">승인·거부 안내</a></p></details>
</section>
<footer><div><a data-compose="correction" href="{node(issue)}">Suggest a correction</a> · <a href="{node(corrections)}">Track corrections</a></div>
<div>Manuscript <a class="source-revision" href="{node(source)}">{revision[:7]}</a> · <a href="{node(history)}">Chapter history</a></div></footer>
</aside><link rel="stylesheet" href="static/composer.css"><script defer src="static/study-math.js"></script><script defer src="static/composer.js"></script>{workbook_script}<script defer src="static/study.js"></script>"""
