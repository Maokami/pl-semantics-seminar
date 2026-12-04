"""Serve the built chapter and run its DOM regression checks in the runner's Chrome."""
import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from threading import Thread
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / 'verso/site/html-multi'
CHAPTER = '/chapter-01/index.html'


class ChapterHandler(SimpleHTTPRequestHandler):
    def do_GET(self):
        url = urlsplit(self.path)
        if url.path in (CHAPTER, '/ko' + CHAPTER):
            script = (ROOT / 'tests/reader-smoke.js').read_text()
            page = (SITE / url.path.lstrip('/')).read_text()
            if url.query == 'inline':
                page = re.sub(r' data-intake-(?:endpoint|sitekey)="[^"]*"', '', page)
                page = page.replace('class="study"', 'class="study" data-intake-endpoint="/mock-intake" data-intake-sitekey="mock-sitekey"')
                page = re.sub(r'<a (data-compose="[^"]+") href="[^"]+">([^<]+)</a>',
                              r'<button type="button" \1>\2</button>', page)
                mock = """<script>window.turnstile = {
                  render(container, options) {
                    if (options.action !== 'reader-feedback') throw new Error('Missing verification action');
                    window.readerChallenge = options;
                    options.callback('challenge-token');
                    return 'widget';
                  },
                  reset() { window.readerChallenge.callback('fresh-token'); }
                };</script>"""
                page = page.replace('</head>', f'{mock}</head>')
            page = page.replace('</body>', f'<script>{script}</script></body>')
            self.send_response(200)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.send_header('Content-Security-Policy', "default-src 'self' data:; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'")
            self.end_headers()
            self.wfile.write(page.encode())
        else:
            super().do_GET()

    def log_message(self, *args):
        pass


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--serve', action='store_true', help='Open the printed URL in the local cmux browser')
    args = parser.parse_args()
    with ThreadingHTTPServer(('127.0.0.1', 0), partial(ChapterHandler, directory=SITE)) as server:
        url = f'http://127.0.0.1:{server.server_port}{CHAPTER}#ch01-s4-p-example-1-2-equation-1'
        if args.serve:
            print(url, flush=True)
            server.serve_forever()
            return
        Thread(target=server.serve_forever, daemon=True).start()
        with TemporaryDirectory() as profile:
            chrome = shutil.which('google-chrome') or shutil.which('chromium')
            if not chrome:
                raise SystemExit('Chrome is required. On macOS use --serve and cmux browser.')
            pages = [url]
            alternate = SITE / 'ko' / CHAPTER.lstrip('/')
            if alternate.is_file() and 'class="study"' in alternate.read_text():
                pages.append(url.replace(CHAPTER, '/ko' + CHAPTER))
            checks = [(page, '1280,900') for page in pages]
            checks += [(page.replace('#', '?inline#'), width) for page in pages for width in ('390,844', '1280,900')]
            for page, width in checks:
                result = subprocess.run([chrome, '--headless', '--disable-gpu', '--disable-dev-shm-usage',
                                         '--window-size=' + width, '--user-data-dir=' + profile,
                                         '--virtual-time-budget=5000', '--dump-dom', page],
                                        stdout=subprocess.PIPE, text=True, timeout=45, check=True)
                if 'data-reader-test="passed"' not in result.stdout:
                    start = result.stdout.find('<body')
                    raise SystemExit('Reader smoke failed: ' + result.stdout[start:result.stdout.find('>', start)+1])
                print('Reader smoke passed:', width, page)
        server.shutdown()


if __name__ == '__main__':
    main()
