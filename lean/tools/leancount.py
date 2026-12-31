#!/usr/bin/env python3
"""leancount.py: how many certificates (proofs/prod) Lean has checked completely, from the summaries of the generated modules
lean/CircleCount/ProdCert/Data/{C,B,S}<id>*.lean (their theorems count the cases) and Data/build.log (a module whose last line says FAIL
does not count).  A certificate is complete when the cases by cones (C), by charts (B) and by charts with trees (S) are all its cases.
Lines: id, checked cases, all cases for the incomplete ones, then the totals."""
import glob, os, re
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
D = os.path.join(R, 'lean', 'CircleCount', 'ProdCert', 'Data')
ids = sorted({int(re.match(r'\d+', os.path.basename(f)).group()) for f in glob.glob(os.path.join(R, 'proofs', 'prod', '*.json.gz*'))})
last = {}
if os.path.exists(os.path.join(D, 'build.log')):
    for l in open(os.path.join(D, 'build.log')):
        w = l.split()
        if len(w) > 1: last[w[0]] = w[1]
pat = re.compile(r'theorem [bs]?summary(\d+)(?:_\d+)? : .* = \[([\d, ]+)\]')


def summary(f):
    with open(f, 'rb') as h:                              # the theorems stand behind the data literal, at the end of the file
        h.seek(0, 2); h.seek(max(0, h.tell() - 2000)); t = h.read().decode('utf-8', 'replace')
    m = pat.search(t)
    return [int(x) for x in m.group(2).split(',')] if m else None


full, part = [], []
for i in ids:
    tot = got = charts = 0
    for k in 'CBS':
        for f in glob.glob(os.path.join(D, f'{k}{i}.lean')) + glob.glob(os.path.join(D, f'{k}{i}_*.lean')):
            s = summary(f)
            if s is None or last.get(os.path.basename(f)[:-5]) == 'FAIL': continue
            one = '_' in os.path.basename(f)
            if k == 'C': tot = s[2]; got += s[3]           # [id, parts, cases, by cones, cones, entries]
            elif one: got += s[3]; charts += 1 if k == 'B' else 0
            else: got += s[3]; charts = max(charts, s[2])  # [id, parts, cases by charts, checked, ...]
    if not tot: tot = charts
    (full if tot and got == tot else part).append((i, got, tot))
for i, got, tot in part:
    if tot: print(i, got, 'of', tot, 'cases')
print(f'{len(full)} of {len(ids)} certificates checked completely, {sum(g for _, g, _ in full + part)} cases; not exported here: {sum(not t for _, _, t in part)}')
