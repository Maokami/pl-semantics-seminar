// Runs on the generated chapter, with external requests disabled by the test server.
window.addEventListener('load', async () => {
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  const dialog = document.querySelector('.reader-composer');
  const menu = document.querySelector('.study-selection');
  const blocks = document.querySelectorAll('main [data-passage]');
  function pick(block) {
    document.querySelector('.passage-picker').click();
    block.click();
  }
  const message = dialog.querySelector('textarea');
  const subject = dialog.querySelector('input[name=subject]');
  const close = () => dialog.querySelector('.cancel').click();
  try {
    const expected = 'ch01-s4-p-example-1-2-equation-1';
    check(location.hash === '#' + expected && document.getElementById(expected).querySelector('code.math'),
          'Historical feedback link did not resolve to the derivation');
    check(document.querySelector('[data-review-source="issues/13"] a:last-child').hash === '#' + expected,
          'Published decision lost its passage');
    const language = document.querySelector('main .edition-switch');
    check(language.previousElementSibling.matches('h1[id]') && !document.querySelector('header .edition-link'), 'Language switch placement');
    check(language.querySelector('[aria-current]').lang === document.documentElement.lang, 'Language switch lost the edition');
    const alternate = language.querySelector('a');
    let pendingTranslation = null;
    if (document.documentElement.lang === 'en') {
      // The build renders a notice at the Korean chapter URL for a stale translation.
      const response = await fetch('ko/chapter-01/index.html');
      check(response.ok, 'Could not load the Korean chapter');
      const koreanChapter = new DOMParser().parseFromString(await response.text(), 'text/html');
      if (koreanChapter.title === '번역 갱신 대기') pendingTranslation = koreanChapter;
    }
    if (pendingTranslation) {
      check(alternate.href === new URL('ko/index.html#ch01', document.baseURI).href,
        'Language switch lost the Korean contents link');
      check(pendingTranslation.querySelector('#original')?.getAttribute('href') === '../../chapter-01/index.html'
        && pendingTranslation.querySelector('a[href="../index.html"]')?.textContent === '한국어판 목차',
        'Pending translation lost its original or contents link');
    } else {
      check(alternate.hash === '#' + expected, 'Language switch lost the passage');
    }
    const discussion = document.querySelector('.discussion-panel');
    check(!discussion.open && !document.querySelector('.feedback-progress').open, 'Chapter footer should start compact');
    check(!document.querySelector('.giscus script'), 'Comments requested before opening discussion');
    const proof = document.getElementById('ch01-s3').parentElement.querySelector('.reading-detail');
    const extra = document.getElementById('ch01-s4').parentElement.querySelector('.reading-detail');
    check(proof && !proof.open && extra && !extra.open, 'Optional arguments should start folded');
    check(!document.getElementById(expected).closest('details'), 'The worked derivation should be visible on first reading');
    const exercise = document.getElementById('board-exercise');
    const exercises = exercise.closest('details[data-kind="exercises"]');
    const hint = exercise.querySelector('details');
    check(exercises && !exercises.open && hint && !hint.open, 'Exercises or hints already expanded');
    const follow = async id => {
      const changed = new Promise(done => window.addEventListener('hashchange', done, {once:true}));
      location.hash = id;
      await changed;
    };
    await follow(proof.querySelector('[data-passage]').id);
    check(proof.open, 'Shared proof passage stayed hidden');
    await follow(hint.querySelector('[data-passage]').id);
    check(exercises.open && hint.open, 'Shared hint stayed hidden');
    await follow(expected);
    pick(blocks[0]);
    const rect = menu.getBoundingClientRect();
    check(rect.width > 0 && rect.left >= 0 && rect.right <= innerWidth + 1, 'Passage menu overflow');
    menu.children[1].click();
    subject.value = 'First passage';
    message.value = 'A question about the first passage';
    message.dispatchEvent(new Event('input'));
    close();
    pick(blocks[1]);
    menu.children[1].click();
    check(message.value === '' && subject.value === '', 'Question draft leaked into another passage');
    close();
    pick(blocks[0]);
    menu.children[1].click();
    check(subject.value === 'First passage' && message.value === 'A question about the first passage', 'Returning to the original passage lost its draft');
    close();
    pick(blocks[0]);
    menu.children[4].click();
    pick(blocks[0]);
    menu.children[4].click();
    check(document.querySelectorAll('.saved div > p').length === 1, 'Duplicate bookmark');
    pick(blocks[1]);
    menu.children[5].click();
    check(menu.hidden && document.activeElement === blocks[1], 'Close lost the reading position');
    // A real DOM range exercises the drag path, which does not use the picker.
    const range = document.createRange();
    range.selectNodeContents(blocks[0]);
    getSelection().removeAllRanges();
    getSelection().addRange(range);
    document.dispatchEvent(new Event('selectionchange'));
    check(!menu.hidden && menu.children[0].hash === '#' + blocks[0].id, 'Selected text lost its passage');
    menu.children[1].click();
    const closed = new Promise(done => dialog.addEventListener('close', done, {once:true}));
    close();
    await closed;
    check(document.activeElement === blocks[0], 'Closing the composer lost the selected passage');
    getSelection().removeAllRanges();
    const korean = document.documentElement.lang === 'ko';
    const publicPath = (korean ? '/ko' : '') + '/chapter-01/';
    let clipboard = '';
    Object.defineProperty(navigator, 'clipboard', {value: {writeText: async text => { clipboard = text; }}});
    const equation = document.getElementById(expected);
    pick(equation);
    await menu.children[0].onclick(new Event('click'));
    check(clipboard.endsWith(publicPath + '#' + expected), 'Copy lost the edition or passage');
    pick(equation);
    await menu.children[3].onclick();
    check(clipboard.startsWith('> ') && clipboard.includes(publicPath + '#' + expected)
      && discussion.open && document.activeElement.id === 'chapter-discussion', 'Discussion quote did not carry its passage');
    for (const action of [1, 2]) {
      pick(equation);
      menu.children[action].click();
      subject.value = 'Clarify the terminology';
      message.value = 'A detailed account of the proposed change. '.repeat(5);
      message.dispatchEvent(new Event('input'));
      let destination;
      window.open = target => { destination = new URL(target); };
      dialog.querySelector('form').requestSubmit();
      check(destination.pathname.endsWith(action === 1 ? '/discussions/new' : '/issues/new')
        && destination.searchParams.get('title') === '[Session 01] Clarify the terminology'
        && destination.searchParams.get('body').includes(message.value.trim())
        && destination.searchParams.get('body').includes(publicPath + '#' + expected),
        'GitHub handoff lost its edition or intent');
      close();
    }
    document.body.dataset.readerTest = 'passed';
  } catch (error) {
    document.body.dataset.readerTest = error.message;
  }
});
