// Verso links to directory indexes. Browsers require the filename on file: URLs.
if (location.protocol === 'file:') {
  document.addEventListener('DOMContentLoaded', () => {
    for (const link of document.querySelectorAll('a[href]')) {
      const url = new URL(link.href);
      if (url.protocol === 'file:' && url.pathname.endsWith('/')) {
        url.pathname += 'index.html';
        link.href = url.href;
      }
    }
  });
}

// Keep the original sections, IDs and permalink links available to the table of contents.
(() => {
  if (!document.querySelector('main .study')) return;
  const kinds = new Map([
    ['연습문제', 'exercises'], ['세미나 읽기', 'seminar'],
    ['해답과 더 읽을거리', 'solutions'], ['출처와 형식화', 'sources'],
    ['Exercises', 'exercises'], ['Reading for the Seminar', 'seminar'],
    ['Solutions and Further Reading', 'solutions'], ['Sources and Formalization', 'sources'],
  ]);
  const alternate = document.querySelector('a.edition-link');
  function updateAlternate() {
    if (!alternate || alternate.pathname.endsWith('/ko/index.html')) return;
    const url = new URL(alternate.href);
    const question = new URL(location.href).searchParams.get('question');
    if (question) url.searchParams.set('question', question);
    url.hash = location.hash;
    alternate.href = url.href;
  }
  updateAlternate();
  window.addEventListener('hashchange', updateAlternate);
  const disclosures = [...document.querySelectorAll('main .reading-detail')];
  for (const heading of document.querySelectorAll('main section > h2[id]')) {
    const name = heading.textContent.replace(/🔗/g, '').trim().replace(/^\d+(?:\.\d+)*\.?\s+/, '');
    if (!kinds.has(name)) continue;
    const section = heading.parentElement;
    const details = document.createElement('details');
    const summary = document.createElement('summary');
    details.className = 'chapter-appendix';
    details.dataset.kind = kinds.get(name);
    const content = [...section.childNodes];
    summary.append(heading);
    details.append(summary, ...content.filter(node => node !== heading));
    if (details.dataset.kind === 'seminar') {
      for (const label of details.querySelectorAll(':scope > p > strong:first-child')) {
        if (/·\s*\d+\s*minutes?\./i.test(label.textContent)) label.classList.add('agenda-label');
        else if (/^Facilitator[’']s hint/i.test(label.textContent)) label.parentElement.classList.add('facilitator-hint');
      }
    }
    section.append(details);
    disclosures.push(details);
  }
  function reveal(hash) {
    let id;
    try { id = decodeURIComponent(hash.slice(1)); } catch { return; }
    let target = document.getElementById(id);
    if (target?.dataset.currentPassage) {
      const current = new URL(location.href);
      current.hash = target.dataset.currentPassage;
      location.replace(current.href);
      return;
    }
    if (!target && id.includes('-p-')) {
      const section = document.getElementById(id.split('-p-')[0]);
      if (section) {
        target = section;
        let notice = document.querySelector('.passage-moved');
        if (!notice) {
          notice = document.createElement('p');
          notice.className = 'passage-moved';
          notice.setAttribute('role', 'status');
        }
        notice.textContent = 'This passage has changed. The link opens its section.';
        section.after(notice);
        section.scrollIntoView();
      }
    }
    if (target?.closest('details')) {
      for (let details = target.closest('details'); details; details = details.parentElement.closest('details')) {
        details.open = true;
      }
      target.scrollIntoView();
    }
  }
  reveal(location.hash);
  window.addEventListener('hashchange', () => reveal(location.hash));
  document.addEventListener('click', event => {
    const a = event.target.closest('a[href]');
    if (!a) return;
    const url = new URL(a.href);
    if (url.pathname === location.pathname && url.origin === location.origin && url.hash === location.hash) reveal(url.hash);
  });
  let closed = [];
  window.addEventListener('beforeprint', () => {
    closed = disclosures.filter(d => !d.open);
    closed.forEach(d => { d.open = true; });
  });
  window.addEventListener('afterprint', () => closed.forEach(d => { d.open = false; }));
})();
