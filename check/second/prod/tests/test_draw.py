"""test_draw: true drawings in the frame.  For every (drawing, gauge, lam): the case of the drawing must be in my case list (with the
orientation rules) and in the repository's (describe + chi.passes_exact), the key of the case must equal the key of the drawing
computed in Lorentz coordinates (gauge independence), and every constraint that a certificate may use in that case must hold at
the drawing, evaluated exactly: all linear rows (mine and the repository's valid_rows), all D and N terms, both nappe terms of every
(future inside point, arc) (mine and the repository's arc_rows), R terms for random integer vectors.
Run with cwd = check/work, python -B.   usage: test_draw.py IDS OUT.jsonl [START END]"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
OUT = SIX + '/check/work/tests/prod'; _os.makedirs(OUT, exist_ok=True)
import sys, os, json, itertools, random, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.getcwd())
import myarr, myframe, mydraw, cmp_cases
sys.path.insert(1, SIX + '/check/first'); os.chdir(SIX + '/check/work'); import qlp, pcert, chi, hyp_lp

CODES = cmp_cases.CODES

def evaluate(fr, alt, cross, non, rng, stats):
    Q = fr.Q; X = fr.ch.X; bad = []
    for s, a, b in myframe.linear_rows(alt):
        stats['rows'] += 1
        if not s * Q(X[a], X[b]) > 0: bad.append(('row', s, a, b))
    tris = list(itertools.combinations(range(6), 3)); ins = alt['inside']
    for P, R in itertools.combinations(tris, 2):
        sh = tuple(sorted(set(P) & set(R))); qpr = Q(X[P], X[R]); d = qpr * qpr - Q(X[P], X[P]) * Q(X[R], X[R])
        if (len(sh) == 2 and sh in cross) or (P in ins and R in ins):
            stats['D'] += 1
            if not d > 0: bad.append(('D', P, R))
        if len(sh) == 2 and sh in non:
            stats['N'] += 1
            if not -d > 0: bad.append(('N', P, R))
    for x, cx in ins.items():
        xv = [cx * v for v in X[x]]
        for P, cP, R, cR in alt['arcs']:
            pv = [cP * v for v in X[P]]; rv = [cR * v for v in X[R]]
            a1 = Q(pv, rv) * Q(xv, rv) - Q(rv, rv) * Q(xv, pv); a2 = Q(pv, rv) * Q(xv, pv) - Q(pv, pv) * Q(xv, rv); stats['A'] += 2
            if not a1 > 0: bad.append(('A1', x, P, R))
            if not a2 > 0: bad.append(('A2', x, P, R))
        for _ in range(3):
            Z = [rng.randint(-5, 5) for _ in range(4)]
            if not any(Z): continue
            r = Q(X[x], Z) ** 2 - Q(X[x], X[x]) * Q(Z, Z); stats['R'] += 1
            if not r >= 0: bad.append(('R', x, Z))
    return bad

def actual_inside(fr, pairs):
    ins = {}
    for (i, j) in pairs:
        for k in range(6):
            if k in (i, j): continue
            t = myframe.tri(i, j, k); x = fr.ch.X[t]
            if fr.Q(x, x) < 0:
                c = fr.future(x)
                if ins.setdefault(t, c) != c: return None
    return ins

def repo_case(A0, p, fr, actual, chif=2):
    """the repository's case for (order, tau) of the drawing whose inside set is the actual one: (rows, passes chi) or None"""
    A = dict(A0); A['C'] = {p[c]: L for c, L in A0['C'].items()}; A['X'] = {v: (p[a], p[b]) for v, (a, b) in A0['X'].items()}; A['S'] = {(v, p[o]): s for (v, o), s in A0['S'].items()}
    T = qlp.tdata(A); chi.MIXED = chif == 2
    four = [pr for pr, vs in sorted(T['pairs'].items()) if all(vs[0][k] != vs[1][k] for k in vs[0])]
    F0 = pcert.Frame(6, fr.order, 0); g = [1.0, 2.0, 3.0, 5.0]; hits = []
    for bits in itertools.product((0, 1), repeat=len(four)):
        r = pcert.describe(T, F0, g, fr.tau, dict(zip(four, bits)))
        if r is None: continue
        lin, ins, arcs = cmp_cases.repo_rows(r[0])
        if {t: c for t, c in ins.items()} == actual: hits.append((bits, r, lin, arcs))
    if len(hits) != 1: return None, len(hits)
    bits, r, lin, arcs = hits[0]
    tr = chi.triples(A)
    if tr is None: return (bits, lin, arcs, None), 1                          # chi.coherent fails: the repository stops (assertion), drops nothing
    return (bits, lin, arcs, chi.passes_exact(tr, pcert.Frame(6, fr.order, r[2]), fr.tau)), 1

def eval_repo(fr, lin, arcs, stats):
    Q = fr.Q; X = fr.ch.X; bad = []
    for s, a, b in lin:
        stats['repo_rows'] += 1
        if not s * Q(X[a], X[b]) > 0: bad.append(('repo_row', s, a, b))
    for x, cx, pr in arcs:
        (P, cP), (R, cR) = sorted(pr); xv = [cx * v for v in X[x]]; pv = [cP * v for v in X[P]]; rv = [cR * v for v in X[R]]
        a1 = Q(pv, rv) * Q(xv, rv) - Q(rv, rv) * Q(xv, pv); a2 = Q(pv, rv) * Q(xv, pv) - Q(pv, pv) * Q(xv, rv); stats['repo_A'] += 2
        if not (a1 > 0 and a2 > 0): bad.append(('repo_A', x, P, R))
    return bad

def main():
    sel = {l.split()[0]: {} for l in open(sys.argv[1]) if l.strip()}; out = open(sys.argv[2], 'w'); total = {'drawings': 0, 'gauges': 0, 'rows': 0, 'problems': 0}
    items = sorted(sel.items(), key=lambda kv: int(kv[0]))
    if len(sys.argv) > 4: items = items[int(sys.argv[3]):int(sys.argv[4])]
    want = {int(k) for k, _ in items}; lines = {}
    with open(os.environ.get('WITFILE', SIX + '/check/work/data/wit_6.txt')) as f:
        for ln in f:
            sp = ln.find(' '); i = int(ln[:sp])
            if i in want and i not in lines: lines[i] = ln
    rng = random.Random(12345)
    blocks = hyp_lp.blocks(sorted(lines), 6)
    for k, info in items:
        i = int(k); rec = {'id': i, 'near': info.get('near'), 'runs': [], 'problems': []}
        if i not in lines: rec['problems'].append('no drawing in wit_6.txt'); out.write(json.dumps(rec) + '\n'); out.flush(); continue
        try:
            idx, circ = mydraw.parse_line(lines[i]); A = myarr.Arr(CODES[i]); w, ins = mydraw.match(A, circ)
        except Exception as e:
            rec['problems'].append('match: ' + repr(e)); out.write(json.dumps(rec) + '\n'); out.flush(); continue
        gauges = [list(range(6))] + [g for g in info.get('gauges', []) if g != list(range(6))]
        gp = list(range(6)); rng.shuffle(gp); gauges.append(gp)
        seen = set()
        for p in gauges:
            if tuple(p) in seen: continue
            seen.add(tuple(p)); mine = myframe.enumerate_cases(A, p)
            X, S, C, pairs = A.relabel(p); cross = set(pairs); non = {pr for pr in itertools.combinations(range(6), 2) if pr not in cross}
            for lam in (1, -1):
                stats = {'rows': 0, 'D': 0, 'N': 0, 'A': 0, 'R': 0, 'repo_rows': 0, 'repo_A': 0}; run = {'perm': p, 'lam': lam}
                try: fr = mydraw.Framed(A, circ, w, ins, p, lam)
                except AssertionError as e: run['skip'] = 'degenerate frame'; rec['runs'].append(run); continue
                act = actual_inside(fr, pairs)
                if act is None: rec['problems'].append(f'{p} {lam}: a triple point with two nappes'); continue
                hits = [(o, t, alt, key) for o, t, alt, key in mine if o == fr.order and t == fr.tau and alt['inside'] == act]
                run['case'] = [list(fr.order), list(fr.tau)]
                if len(hits) != 1: rec['problems'].append(f'{p} {lam}: drawing case {fr.order} {fr.tau} found {len(hits)} times in my list'); continue
                o, t, alt, key = hits[0]
                dk = mydraw.drawing_key(fr)
                if key != dk: rec['problems'].append(f'{p} {lam}: key of the case differs from the key of the drawing')
                bad = evaluate(fr, alt, cross, non, rng, stats)
                if bad: rec['problems'].append(f'{p} {lam}: {len(bad)} constraints fail: {bad[:3]}')
                rc, nh = repo_case(blocks[i], p, fr, act)
                if rc is None: rec['problems'].append(f'{p} {lam}: repository case found {nh} times')
                else:
                    bits, lin, arcs, chok = rc
                    if chok is None: run['repo_chi'] = 'not applicable (coherent is None)'
                    elif not chok: rec['problems'].append(f'{p} {lam}: the repository orientation filter drops the case of the drawing')
                    if lin != frozenset(myframe.linear_rows(alt)): rec['problems'].append(f'{p} {lam}: repository rows differ from mine')
                    bad2 = eval_repo(fr, lin, arcs, stats)
                    if bad2: rec['problems'].append(f'{p} {lam}: {len(bad2)} repository constraints fail: {bad2[:3]}')
                run['stats'] = stats; rec['runs'].append(run)
        rec['dkey'] = list(mydraw.drawing_key(mydraw.Framed(A, circ, w, ins, list(range(6)), 1)))
        out.write(json.dumps(rec) + '\n'); out.flush(); total['drawings'] += 1; total['gauges'] += len(rec['runs']); total['rows'] += sum(r.get('stats', {}).get('rows', 0) for r in rec['runs']); total['problems'] += len(rec['problems'])
    print('true drawings in the frame:', total)

if __name__ == '__main__': main()
