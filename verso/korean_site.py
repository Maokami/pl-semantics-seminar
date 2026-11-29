"""Render synchronized Verso manuscripts with the same passage addresses in both editions."""
from html import escape, unescape
import json
import re
import subprocess

from study import board_exercise
from translation import ROOT, chapter_paths, state, terms, verify

BLOCK = re.compile(r'<(?P<tag>p|pre)\b(?P<attrs>[^>]*)>(?P<body>.*?)</(?P=tag)>', re.S)
HEADING = re.compile(r'<h[123](?: id="[^"]*")?>\s*(.*?)<span class="permalink-widget', re.S)


def manuscript(page):
    start = page.index('<section>', page.index('<main>'))
    end = page.rindex('</section>', start, page.index('<aside class="study"', start)
                      if '<aside class="study"' in page[start:] else page.index('</main>', start))
    return start, end + len('</section>')


def localized_page(en, ko, number, available):
    start, end = manuscript(en)
    left, right = manuscript(ko)
    original, translated = en[start:end], ko[left:right]
    board = board_exercise(number, translated, korean=True)
    english_blocks = list(BLOCK.finditer(original))
    if len(english_blocks) != len(list(BLOCK.finditer(translated))):
        raise ValueError(f'Chapter {number}: paragraph alignment failed')
    blocks = iter(english_blocks)
    def align(match):
        reference = next(blocks)
        if reference['tag'] != match['tag']:
            raise ValueError(f'Chapter {number}: mismatched paragraph kind')
        aliases = ''.join(re.findall(r'<span id="[^"]+" data-current-passage="[^"]+"></span>', reference['body']))
        return f'<{match["tag"]}{reference["attrs"]}>{aliases}{match["body"]}</{match["tag"]}>'
    translated = BLOCK.sub(align, translated)
    slug = f'chapter-{number:02}'
    translated = translated.replace('<h1>', f'<h1 id="ch{number:02}">', 1)
    translated = translated.replace('<strong>칠판에서 풀 사례.</strong>',
                                    f'<strong><a href="{slug}/#board-exercise">칠판에서 풀 사례.</a></strong>', 1)
    translated = translated.replace('<strong>이번 시간에 다룰 내용.</strong>',
                                    f'<strong>이번 시간에 다룰 내용.</strong> <a href="{slug}/#ch{number:02}-notes">출처와 증명 상태</a>', 1)
    if number == 1:
        translated = translated.replace('>출처와 증명 상태</a>', '>출처와 증명 상태</a> · '
                                        '<a href="chapter-01/#ch01-s8">60분 세미나 진행안</a>', 1)
    shell = en[:start] + '⟪chapter⟫' + en[end:]
    eng_heads, ko_heads = HEADING.findall(original), HEADING.findall(translated)
    if len(eng_heads) != len(ko_heads):
        raise ValueError(f'Chapter {number}: heading alignment failed')
    for old, new in zip(eng_heads, ko_heads):
        # Verso's sidebar and page title omit the section number.
        a, b = [re.sub(r'^\d+(?:\.\d+)*\.\s*', '', s.strip()) for s in (old, new)]
        shell = shell.replace('>' + a + '<', '>' + b + '<')
    shell, count = re.subn(r'(<div class="meeting-tools"[^>]*>).*?(?=<div class="lean-lab"|<details class="presenter")',
                           lambda m: m[1] + board, shell, count=1, flags=re.S)
    if count != 1:
        raise ValueError(f'Chapter {number}: missing board exercise')
    page = shell.replace('⟪chapter⟫', translated)
    page = page.replace('<html lang="en">', '<html lang="ko">').replace('<base href="./../">', '<base href="../../">')
    page = page.replace(f'/verso/PLBook/Ch{number:02}.lean', f'/verso/PLBook/Translations/Ch{number:02}.lean')
    # Both editions must use the same giscus term before a numbered thread exists.
    thread_title = escape(unescape(eng_heads[0]).strip(), quote=True)
    page = page.replace('data-session=', f'data-english-title="{thread_title}" data-session=', 1)
    page = re.sub(r'href="find/\?domain=Verso.Genre.Manual.section&amp;name=(ch\d+[-\w]*)"',
                  lambda m: f'href="{slug}/#{m[1]}"', page)
    return re.sub(r'href="chapter-(\d\d)/', lambda m: f'href="ko/chapter-{m[1]}/'
                  if int(m[1]) in available else m[0], page)


def edition_link(page, target, label, lang):
    link = f'<a class="edition-link" lang="{lang}" hreflang="{lang}" href="{target}">{label}</a>'
    return re.sub(r'</h1>', lambda _: '</h1>' + link, page, count=1)


def publish(site, work):
    states = {n: state(n) for n in range(1, 39)}
    available = {n for n in states if states[n] == 'current'}
    for n in sorted(available):
        verify(n)
    if available:
        modules = [f'PLBook.Translations.Ch{n:02}' for n in sorted(available)]
        subprocess.run(['lake', 'build', *('+' + name for name in modules)], cwd=ROOT, check=True)
        # Include all chapter slots to retain the original numbering even if a translation is stale.
        slots = ['{include 1 PLBook.Translations.Ch%02d}' % n if n in available
                 else f'# Session {n}' for n in range(1, max(available) + 1)]
        driver = work / 'KoreanEdition.lean'
        driver.write_text('\n'.join('import ' + name for name in modules) +
                          '\nopen Verso Verso.Genre Verso.Genre.Manual\n#doc (Manual) "프로그래밍 언어" =>\n' +
                          '\n\n'.join(slots) +
                          '\n')
        subprocess.run(['lake', 'env', 'lean', '--root=' + str(work), '-o',
                        str(work / 'KoreanEdition.olean'), str(driver)], cwd=ROOT, check=True)
        main = work / 'RenderKorean.lean'
        main.write_text('import KoreanEdition\nopen Verso Verso.Genre Verso.Genre.Manual\n'
                        'def main := manualMain (%doc KoreanEdition) (config := { htmlDepth := 1, emitHtmlMulti := .immediately })\n')
        search = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, text=True).strip()
        subprocess.run(['lake', 'env', 'env', f'LEAN_PATH={work}:{search}', 'lean', '--run', str(main),
                        '--output', str(work / 'translated')], cwd=ROOT, check=True)
    index = []
    for n, status in states.items():
        slug = f'chapter-{n:02}'
        path = site / slug / 'index.html'
        english = path.read_text()
        en_source, ko_source = chapter_paths(n)
        name = re.search(r'#doc \(Manual\) "([^"]+)"', en_source.read_text())[1]
        if n in available:
            raw = (work / 'translated/html-multi' / slug / 'index.html').read_text()
            korean = localized_page(english, raw, n, available)
            dest = site / 'ko' / slug / 'index.html'
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(edition_link(korean, f'{slug}/index.html', 'English', 'en'))
            path.write_text(edition_link(english, f'ko/{slug}/index.html', '한국어', 'ko'))
            ko_name = re.search(r'#doc \(Manual\) "([^"]+)"', ko_source.read_text())[1]
            row = f'<a href="{slug}/index.html">{escape(ko_name)}</a>'
        else:
            if status == 'stale':
                dest = site / 'ko' / slug / 'index.html'
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text('<!doctype html><html lang="ko"><meta charset="utf-8">'
                                '<meta name="viewport" content="width=device-width, initial-scale=1">'
                                '<title>번역 갱신 대기</title><h1>번역 갱신 대기</h1>'
                                '<p>원문 또는 용어가 바뀌어 이 장의 번역을 다시 대조하고 있습니다.</p>'
                                f'<a id="original" href="../../{slug}/index.html">같은 위치의 영어 원문</a> · '
                                '<a href="../index.html">한국어판 목차</a>'
                                '<script>document.querySelector("#original").hash=location.hash;</script></html>')
            label = '원문 변경 · 번역 갱신 대기' if status == 'stale' else '번역 대기'
            row = f'<a href="../{slug}/index.html" lang="en">{escape(name)}</a> · {label}'
            path.write_text(edition_link(english, f'ko/index.html#ch{n:02}', f'한국어 · {label}', 'ko'))
        index.append(f'<li id="ch{n:02}">{row}</li>')
    out = site / 'ko'
    out.mkdir(exist_ok=True)
    (out / 'terms.json').write_text(json.dumps(list(terms().values()), indent=2, ensure_ascii=False) + '\n')
    (out / 'index.html').write_text('<!doctype html><html lang="ko"><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1"><title>한국어판 목차</title>'
        '<link rel="stylesheet" href="../static/reader.css"><main class="edition-index"><h1>한국어판 목차</h1>'
        '<p>영어 정본과 대조한 장부터 공개합니다. 대기 중인 장은 영어 원문으로 연결됩니다.</p>'
        '<p><a href="../index.html">English edition</a> · <a href="../glossary/index.html">영한 용어집</a> · '
        '<a href="terms.json">용어 데이터와 출처 (JSON)</a></p><ol>' + ''.join(index) + '</ol></main></html>')
    home = site / 'index.html'
    home.write_text(edition_link(home.read_text(), 'ko/index.html', '한국어판 목차', 'ko'))
