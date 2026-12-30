#!/usr/bin/env python3
"""Put the pages together.

    python3 page/build.py      page/src/ and page/generated/  ->  dist/

dist/index.html is the explanation with the Lean proof, dist/lecture.html the animation for lectures.
Each is one file and needs nothing else (the fonts come from Google Fonts)."""
import json, os, re
SITE = 'https://powersort.github.io'                                  # the website that the pages belong to
URL = SITE + '/verified-powersort/'                                   # where they are published
REPO = 'https://github.com/powersort/verified-powersort'              # where the sources are
HERE = os.path.dirname(os.path.abspath(__file__)); DIST = os.path.join(HERE, '..', 'dist')
def read(*path): return open(os.path.join(HERE, *path), encoding='utf-8').read()
src = lambda f: read('src', f)

PAGE = '''<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <meta name="description" content="{about}" />
  <title>{title}</title>
  <link rel="canonical" href="{url}" />
  <link rel="preconnect" href="https://fonts.googleapis.com" />
  <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin />
  <link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@400;500;600;700&family=IBM+Plex+Sans:wght@400;600;700&display=swap" />
  <link rel="icon" href="{icon}" type="image/svg+xml" />
  <script data-goatcounter="https://power-sort.goatcounter.com/count" async src="//gc.zgo.at/count.js"></script>
  <style>
{css}
  </style>
</head>
<body>
{body}
<script>
"use strict";
{js}
</script>
</body>
</html>
'''
def write(name, title, about, css, body, js):
    for key, text in (('PICTOGRAMS', src('pictograms.html')), ('MEMORIAM', src('memoriam.html')), ('LOGO_TIGHT', src('logo-tight.b64')),
                      ('LOGO_SQUARE', src('logo-square.b64')), ('SITE', SITE), ('REPO', REPO)):
        body = body.replace('{{' + key + '}}', text)
    assert '{{' not in body, re.findall(r'\{\{.{0,30}', body)[:3]
    page = PAGE.format(title=title, about=about, url=URL + ('' if name == 'index.html' else name), icon=src('logo-square.b64'), css=css, body=body, js=js)
    os.makedirs(DIST, exist_ok=True); open(os.path.join(DIST, name), 'w', encoding='utf-8').write(page)
    print(f'dist/{name} ({len(page.encode()) // 1000} kB)')
model = src('model.js').split('if (typeof module')[0]                 # without the line for Node.js

panels = json.loads(read('generated', 'lean-panels.json'))
body = re.sub(r'\{\{LEAN:([\w-]+)\}\}', lambda m: panels.pop(m.group(1)), src('page.html'))
assert not panels, ('Lean panels without a place on the page', list(panels))
write('index.html', "Powersort's merge cost, explained",
      "Why Powersort's merge cost is at most n(H + 2) and why its stack never holds more than lg n + 1 runs: an interactive "
      "explanation in pictures, with the complete machine-checked Lean proof next to them.",
      ''.join(src(f) for f in ('base.css', 'page.css', 'lean.css')), body,
      '\n'.join([model, src('stage.js'), read('generated', 'lean-hover.js'), src('lean.js'), src('pictures.js')]))

write('lecture.html', "Powersort's merge-cost bound, step by step",
      "A guided, animated walk through the proof that Powersort's merge cost is at most n(H + 2): piles, midpoint intervals and "
      "sieves, one step at a time.",
      src('base.css') + src('lecture.css'), src('lecture.html'), model + '\n' + src('lecture.js'))
