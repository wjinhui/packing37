"""Build a self-contained bilingual guide with python -I build_guide.py."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DOCS = ROOT / 'docs'


def source(name):
    return (DOCS / name).read_text(encoding='utf-8')


def page(name, other):
    html = source(name)
    style = '<link rel="stylesheet" href="guide.css">'
    assert style in html and f'href="{other}"' in html
    html = html.replace(style, '<style>' + source('guide.css') + '</style>')
    html = html.replace(f'href="{other}"', 'href="#switch"')
    scripts = []
    for file in ('guide.js', 'experiments.js'):
        tag = f'<script defer src="{file}"></script>'
        assert tag in html
        html = html.replace(tag, '')
        scripts.append(source(file))
    return html.replace('</main>', '</main><script>\n' + '\n'.join(scripts) + '\n</script>')


if __name__ == '__main__':
    out = ROOT / 'dist' / 'packing37-guide.html'
    out.parent.mkdir(exist_ok=True)
    cn = page('zh.html', 'index.html')
    en = page('index.html', 'zh.html')
    body = en.split('<main>', 1)[1].split('</main>', 1)[0]
    title = en.split('<title>')[1].split('</title>')[0]
    toggle = '''<script>
if (location.search === '?en') {
  document.documentElement.lang = 'en';
  document.title = %s;
  document.querySelector('main').innerHTML = %s;
}
document.querySelector('.language').href = location.search === '?en' ? '?' : '?en';
</script>''' % (json.dumps(title), json.dumps(body, ensure_ascii=False).replace('<', r'\u003c'))
    out.write_bytes(cn.replace('</main>', '</main>' + toggle).encode())
    print(out)
