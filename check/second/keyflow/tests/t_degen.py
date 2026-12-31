"""t_degen.py -- real degenerate positions with triple points AND touching circles (states of Section 14.3).
A drawing is moved; at a flip the triangle stays a point (Z), at the contact of two circles they stay touching (W).  At every
state and pencil that keeps it, the motion of the degenerate position is computed (sim.py; also 'meet': b through T_w, and the
flat end of a circle touching a and b), and compared with the rules of degen.py (refusals, the ends of degen.can_end, the
intersection of the lists of the resolutions; every resolution is a real drawing and its first event is computed too).
usage: t_degen.py IDS OUT [SEED] [STEPS]"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
OUT = SIX + '/check/work/tests/keyflow'; _os.makedirs(OUT, exist_ok=True)
import sys, os, json, time, math, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, kf, sim
os.chdir(SIX + '/check/work'); sys.path.insert(0, SIX + '/check/first')
import keyverify as V, degen
from t_motion import repo_arr, load_wit, PENCILS


def keeps(p, Z, W):
    a, b, D = p
    if D < 2: return all(a in z or b in z for z, _ in Z) and all(a in w or b in w for w, _ in W)
    return all(b not in z or a in z for z, _ in Z) and all(b not in w or set(w) == {a, b} for w, _ in W)


def tangent_point(P, w):
    """the double zero of Q on the line L_w"""
    u, v = sim.nullspace(P.H[list(w)], 2)
    A, B, C = P.Q(u, u), P.Q(u, v), P.Q(v, v)
    x = (-B / A, 1.0) if abs(A) > abs(C) else (1.0, -B / C)
    T = x[0] * u + x[1] * v
    if P.Q(T, P.e) > 0: T = -T
    return T / np.linalg.norm(T)


def resolution_matrix(P, pts, signs, r):
    """G + r S, S of least Frobenius norm with S(X, X) = sign for the unit vectors of the points"""
    if not pts: return P.G.copy()
    X = [x / np.linalg.norm(x) for x in pts]
    Gm = np.array([[(x @ y) ** 2 for y in X] for x in X]); mu = np.linalg.solve(Gm, np.array(signs, dtype=float))
    S = sum(m * np.outer(x, x) for m, x in zip(mu, X))
    return P.G + r * S * np.max(np.abs(P.G))


def motion_roots(P, p, Z, W):
    """roots of all event functions of the degenerate position (tri of Z and pairs of W left out), with 'meet'"""
    a, b, D = p; M = sim.Motion(P, p, {z for z, _ in Z}); out = []
    wset = {w for w, _ in W}
    zset = {z for z, _ in Z}
    for name, c in M.functions():
        if name[0] == 'pair' and tuple(name[1]) in wset: continue
        if name[0] == 'tri' and tuple(name[1]) in zset: continue
        if name[0] == 'tri' and D >= 2 and any(set(w) <= set(name[1]) for w in wset): name = ('tri-w', name[1])
        c = np.array(c, dtype=float); m = np.max(np.abs(c))
        if m == 0 or np.max(np.abs(c[1:])) < 1e-12 * m: continue
        for r in sim.pos_roots(c): out.append((r, name))
    if D >= 2:
        for w in wset:
            if b in w: continue
            T = tangent_point(P, w); c = [P.H[b] @ T, (1 if D == 2 else -1) * (P.H[a] @ T)]
            for r in sim.pos_roots(c): out.append((r, ('meet', w)))
    out.sort(); return out


def check_state(P, A, key, Z, W, p, out, meta):
    zs = [z for z, _ in Z]; ws = [w for w, _ in W]; a, b, D = p
    RA = repo_arr(A)
    try:
        T = degen.special(RA, frozenset(Z), frozenset(W))
        if T is None: return None
        can = degen.can_end(RA, T, frozenset(W), p)
    except (degen.Bad, AssertionError) as e: can = f'bad: {e}'
    # combinatorial resolutions
    faces = {(tuple(sorted(x[0] for x in F)), m): F for m, F in A.faces()}
    res = []
    for n in range(len(Z) + 1):
        for s in itertools.combinations(range(len(Z)), n):
            B = A
            for k in s: B = kf.flip(B, [F for m, F in B.faces() if (tuple(sorted(x[0] for x in F)), m) == Z[k]][0])
            for n2 in range(len(W) + 1):
                for u in itertools.combinations(range(len(W)), n2):
                    C = B
                    for k in u: C = kf.collapse(C, [F for m, F in C.faces() if len(F) == 2 and (tuple(sorted(x[0] for x in F)), m) == W[k]][0])
                    res.append(((s, u), C))
    lists = []; refused = False
    pairs = lambda c: sum(set(c) <= set(z) for z in zs)
    for _, C in res:
        if not C.connected(): refused = True; lists.append(set()); continue
        e, L = kf.events(C, key, p); S = {n for n, _, _ in L}; lists.append(S)
        for kind, c, _ in S:
            if kind == 'minor' and any(set(z) <= set(c) for z in zs): refused = True
            if kind == 'collapse' and pairs(c): refused = True
            if kind == 'flip' and D > 1 and any(set(w) <= set(c) for w in ws): refused = True
            if (kind == 'flip' and c in zs) or (kind in ('collapse', 'create') and c in ws): refused = True
    names = set.intersection(*lists) if lists else set()
    roots = motion_roots(P, p, Z, W)
    rec = dict(meta, Z=zs, W=ws, p=p, refused=refused, can_end=can)
    if not roots or roots[0][1] == ('det',):
        if roots and len(roots) > 1 and roots[1][0] - roots[0][0] < 1e-7 * max(1, roots[0][0]):
            nm2 = roots[1][1]
            rec['kind'] = 'end-singular+' + str(nm2)
            if nm2[0] == 'plane' and D < 2: rec['kind'] = 'flat-end'
        else: rec['kind'] = 'end-inf' if not roots else 'end-singular'
        rec['ok'] = refused or can is True or isinstance(can, str)
        out.write(json.dumps(rec) + '\n'); return None
    t1, nm = roots[0]; t2 = roots[1][0] if len(roots) > 1 else 2 * t1 + 1
    rec['nm'] = str(nm); rec['t'] = t1
    if t1 > 1e4: rec['kind'] = 'large-t'; out.write(json.dumps(rec) + '\n'); return None
    if t1 < 1e-5: rec['kind'] = 'tiny-t'; out.write(json.dumps(rec) + '\n'); return None
    if t2 - t1 < 1e-7 * max(1.0, t1):
        rec['kind'] = 'close'; rec['names'] = [str(x[1]) for x in roots[:3]]
        if {roots[0][1][0], roots[1][1][0]} == {'det', 'plane'} and D < 2: rec['kind'] = 'flat-end'; rec['ok'] = refused or can is True or isinstance(can, str)
        out.write(json.dumps(rec) + '\n'); return None
    exc = (nm[0] == 'pair' and any(set(nm[1]) <= set(z) for z in zs)) or (nm[0] == 'minor' and any(set(z) <= set(nm[1]) for z in zs)) or nm[0] in ('meet', 'tri-w')
    rec['kind'] = 'event'; rec['exception'] = exc
    if nm[0] == 'plane': rec['kind'] = 'PLANE-FIRST'; rec['ok'] = refused; out.write(json.dumps(rec) + '\n'); return None
    if exc or refused or can is True:
        rec['ok'] = refused or can is True or isinstance(can, str); out.write(json.dumps(rec) + '\n'); return (nm, t1)
    pts = [sim.cof3(*P.H[list(z)]) for z in zs] + [tangent_point(P, w) for w in ws]
    for r in (1e-7, 1e-9, 1e-11):
        got = resolve(P, pts, res, Z, W, p, key, r)
        sets = [set(g[0]) if g is not None and isinstance(g[0], tuple) else None for g in got]
        if all(x is not None for x in sets) and set.intersection(*sets): break
    rec['r'] = r; rec['res'] = [str(g) for g in got]
    if any(x is None for x in sets): rec['ok'] = 'undecided'
    else:
        common = set.intersection(*sets); rec['common'] = sorted(common)
        rec['ok'] = bool(common & {str(x) for x in names})
    out.write(json.dumps(rec) + '\n')
    return (nm, t1)


def resolve(P, pts, res, Z, W, p, key, r):
    got = []
    for s, C in res:
        signs = [(-1 if k in s[0] else 1) for k in range(len(Z))] + [(-1 if k in s[1] else 1) for k in range(len(W))]
        got.append(None)
        for flipsign in (1, -1):
            Gs = resolution_matrix(P, pts, [flipsign * x for x in signs], r)
            try: Ps = sim.Pos(Gs, P.H, P.e)
            except AssertionError: continue
            As, sep = Ps.arrangement()
            if As is None: continue
            j = next((j for j, (_, C2) in enumerate(res) if C2.tokens() == As.tokens()), None)
            if j is None: continue
            r2 = sim.Motion(Ps, p).first()
            if not r2: got[-1] = ('end', j); break
            ta, na = r2[0]; tb = r2[1][0] if len(r2) > 1 else 2 * ta + 1
            d = 0.25 * min(ta, tb - ta); M2 = sim.Motion(Ps, p)
            Ab, _ = M2.at(ta - d).arrangement(); Aa, _ = M2.at(ta + d).arrangement()
            if Ab is None or Aa is None or Ab.tokens() != As.tokens(): got[-1] = ('extract', j); break
            ka, _ = M2.at(ta + d).key(); _, L = kf.events(As, key, p)
            hits = sorted({str(n) for n, B, q in L if (B is not None and B.tokens() == Aa.tokens() and q == ka) or (B is None and not Aa.connected() and n[0] in ('collapse', 'flip', 'create'))})
            got[-1] = (tuple(hits), j, ta); break
    return got


def walk(i, circ, rnd, out, steps):
    P = sim.from_drawing(circ); A, _ = P.arrangement(); key, _ = P.key(); Z = []; W = []
    for depth in range(steps + 1):
        cand = [p for p in PENCILS if keeps(p, Z, W)]; rnd.shuffle(cand); nxt = None
        for p in cand[:40]:
            ev = check_state(P, A, key, Z, W, p, out, {'id': i, 'depth': depth})
            if ev is None or nxt is not None or depth == steps: continue
            nm, t1 = ev
            M = sim.Motion(P, p, {z for z, _ in Z}); Pn = M.at(t1)
            if nm[0] == 'tri':
                R = tuple(nm[1]); X = sim.cof3(*P.H[list(R)])
                if Pn.Q(X, Pn.e) > 0: X = -X
                cands = [(m, F) for m, F in A.faces() if len(F) == 3 and tuple(sorted(x[0] for x in F)) == R and all((Pn.H[k] @ X < 0) == (m[k] == 1) for k in range(6) if k not in R)]
                if len(cands) == 1: nxt = (Pn, A, Z + [(R, cands[0][0])], W)
            elif nm[0] == 'pair' and not any(set(nm[1]) <= set(z) for z, _ in Z) and len(W) < 3:
                w = tuple(nm[1]); Tp = tangent_point(Pn, w)
                if A.cross(*w):           # a digon of A collapses: A keeps it
                    cands = [(m, F) for m, F in A.faces() if len(F) == 2 and tuple(sorted(x[0] for x in F)) == w and all((Pn.H[k] @ Tp < 0) == (m[k] == 1) for k in range(6) if k not in w)]
                    if len(cands) == 1: nxt = (Pn, A, Z, W + [(w, cands[0][0])])
                else:                     # a digon is created: the new base arrangement is the one after the event
                    d = 1e-6 * max(1.0, t1); An, _ = M.at(t1 + d).arrangement()
                    if An is None: continue
                    cands = [(m, F) for m, F in An.faces() if len(F) == 2 and tuple(sorted(x[0] for x in F)) == w and all((Pn.H[k] @ Tp < 0) == (m[k] == 1) for k in range(6) if k not in w)]
                    if len(cands) == 1 and not Z: nxt = (Pn, An, Z, W + [(w, cands[0][0])])
        if nxt is None or len(nxt[2]) + len(nxt[3]) > 4: return
        P, A, Z, W = nxt
        try:
            if degen.special(repo_arr(A), frozenset(Z), frozenset(W)) is None: return
        except degen.Bad: return


if __name__ == '__main__':
    ids = [int(x) for x in open(sys.argv[1]).read().split()]; seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    steps = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    Wt = load_wit(ids); out = open(sys.argv[2], 'w'); rnd = random.Random(seed); t = time.time()
    for n, i in enumerate(ids):
        if i in Wt:
            try: walk(i, Wt[i], random.Random(f'{seed}:{i}'), out, steps)
            except Exception as e: out.write(json.dumps({'id': i, 'kind': 'ERROR', 'err': f'{type(e).__name__}: {e}'}) + '\n')
            out.flush()
        if n % 10 == 0: print(n, i, f'{time.time() - t:.0f}s', flush=True)
    out.close(); kinds = {}; wrong = 0
    for l in open(sys.argv[2]):
        r = json.loads(l); kinds[r['kind']] = kinds.get(r['kind'], 0) + 1
        wrong += r['kind'] in ('event', 'end-singular', 'end-inf', 'flat-end') and r.get('ok') is False and not (r.get('refused') or r.get('exception') or r.get('common'))      # common: several listed events give the same arrangement
    print('tests', sum(kinds.values()), kinds, 'events or ends that the lists do not allow:', wrong)
