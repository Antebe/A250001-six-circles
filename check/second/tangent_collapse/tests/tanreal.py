"""tanreal: the rows of tangent-length certificates at true drawings (written for this review).
For each drawing (data/wit_6.txt) and a random gauge, in both representations of plane 5: the case of the drawing is found in my
enumeration and in the repository's; every candidate row of the finite kinds is offered to both checkers (my tanchk.Case and the
repository's tanverify.Rows); every accepted row is evaluated at the drawing (1) from its definition and (2) for the linear kinds and
a sample of the others, as the polynomial that the checker builds.  A strict row must be > 0, a weak one >= 0, and the polynomial
values must equal the values from the definition.  cwd = check/work (the repository modules are imported read-only)."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, os, random, itertools, time, collections
import mpmath
TOOLS = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, TOOLS)
sys.path[1:1] = [SIX + '/check/first']; os.chdir(SIX + '/check/work')
import drawing as DW, realframe as RF, arr, cases as CS, tanchk as TC, frame as FR
import tanverify as TV, qlp, chi, prodverify as PV
mpmath.mp.dps = 40
TOL = mpmath.mpf(10) ** -25
DATA = SIX + '/check/work/data/arr_6.txt'
TRI = FR.TRI


import pcert
G0 = (1.3, 0.7, 1.1, 1.7)


def repo_case(A, p, order, tau, fut):
    """the repository's case for (order, tau) with the given future signs: pcert.describe for this order and tau only, and the
    orientation rule chi.passes_exact (the same functions that chi.cases uses)"""
    A2 = dict(A); A2['C'] = {p[c]: L for c, L in A['C'].items()}; A2['X'] = {v: (p[a], p[b]) for v, (a, b) in A['X'].items()}; A2['S'] = {(v, p[o]): s for (v, o), s in A['S'].items()}
    T = qlp.tdata(A2); chi.MIXED = True; tr = chi.triples(A2)
    four = [pp for pp, vs in sorted(T['pairs'].items()) if all(vs[0][k] != vs[1][k] for k in vs[0])]
    F0 = pcert.Frame(6, list(order), 0); hits = []
    import numpy as np
    for bits in itertools.product((0, 1), repeat=len(four)):
        r = pcert.describe(T, F0, np.array(G0), list(tau), dict(zip(four, bits)))
        if r is None: continue
        rows = r[0]; Fr = pcert.Frame(6, list(order), r[2])
        if tr is None or not chi.passes_exact(tr, Fr, list(tau)): continue
        f = {}
        for sg, va, vb in rows:
            if sg == -1 and va == vb and len(va) == 1 and va[0][0] == -1: f[tuple(va[0][1])] = va[0][2]
        if f == fut: hits.append((bits, rows))
    cross = {tuple(sorted(ab)) for ab in A2['X'].values()}
    return hits, cross


class Vals:
    def __init__(s, F):
        s.F = F; s.q = [RF.mp(x) for x in F.q]; s.g = F.g; s.T = {t: F.QX(t, t) for t in TRI}; s.t = {t: mpmath.sqrt(abs(RF.mp(s.T[t]))) for t in TRI}
        s.side = {t: (1 if s.T[t] > 0 else -1) for t in TRI}
        s.minor = {}; s.scale = 1 + max(abs(RF.mp(s.T[x])) for x in TRI); s.gm = [RF.mp(x) for x in F.g]; s.mc = {}
    def Q(s, a, b):
        k = (a, b) if a <= b else (b, a)
        if k not in s.minor: s.minor[k] = RF.mp(s.F.QX(*k))
        return s.minor[k]
    def absminor(s, a, b):
        S = tuple(sorted(set(a) | set(b)))
        if S not in s.minor: s.minor[S] = abs(RF.mp(FR.peval(s.F.F.minor[S], s.g)))
        return s.minor[S]
    def poly(s, p):
        return sum(RF.mp(c) * mpmath.mpf(FR.peval({e: 1}, s.g)) if False else RF.mp(c * FR.peval({e: 1}, s.g)) for e, c in p.items())
    def unknown(s, k):
        if k[0] in ('q', 'Q'): return s.q[k[1]]
        if k[0] == 'y': return s.t[k[1]] * s.t[k[2]]
        if k[0] in ('qq', 'QQ'): return s.q[k[1]] * s.q[k[2]]
        if k[0] == 'QQQ': return s.q[k[1]] * s.q[k[2]] * s.q[k[3]]
        raise KeyError(k)
    def mono(s, e):
        if e not in s.mc:
            v = mpmath.mpf(1)
            for gi, ei in zip(s.gm, e): v *= gi ** ei
            s.mc[e] = v
        return s.mc[e]
    def pval(s, p): return sum(c * s.mono(e) for e, c in p.items())
    def row(s, R): return sum(s.unknown(k) * s.pval(p) for k, p in R.items())


def semantic(r, V, sideof):
    """the value of a row from its definition in the paper (linear kinds and single factors)"""
    k = r[0]; Q = V.Q; t = V.t
    if k == 's': return sideof[r[1]] * Q(r[1], r[1])
    if k == 'l': return r[3] * Q(r[1], r[2])
    if k in ('c', 'o', 'i'): return r[3] * Q(r[1], r[2]) - t[r[1]] * t[r[2]]
    if k == 'n': return t[r[1]] * t[r[2]] + r[3] * Q(r[1], r[2])
    if k == 't': return t[r[1]]
    if k == 'd': _, e, a, b, c = r; return V.absminor(b, c) * t[a] + V.absminor(a, c) * t[b] - V.absminor(a, b) * t[c]
    if k == 'r': _, e, a, b, c = r; return V.absminor(a, b) * t[c] - V.absminor(b, c) * t[a] - V.absminor(a, c) * t[b]
    if k == 'C': return Q(r[1], r[2]) ** 2 - Q(r[1], r[1]) * Q(r[2], r[2])
    if k == 'N': return Q(r[1], r[1]) * Q(r[2], r[2]) - Q(r[1], r[2]) ** 2
    if k == 'F': _, x, u, a, v, b = r; return a * b * (Q(u, x) * Q(x, v) - Q(x, x) * Q(u, v))
    if k in ('p', 'P'): return semantic(r[1], V, sideof) * semantic(r[2], V, sideof)
    raise KeyError(k)


def exact_value(r, F):
    Q = F.QX; k = r[0]
    if k == 's': return (1 if Q(r[1], r[1]) > 0 else -1) * Q(r[1], r[1])
    if k == 'l': return r[3] * Q(r[1], r[2])
    if k == 'C': return Q(r[1], r[2]) ** 2 - Q(r[1], r[1]) * Q(r[2], r[2])
    if k == 'N': return Q(r[1], r[1]) * Q(r[2], r[2]) - Q(r[1], r[2]) ** 2
    if k == 'F': _, x, u, a, v, b = r; return a * b * (Q(u, x) * Q(x, v) - Q(x, x) * Q(u, v))
    return None


def candidates():
    out = {'s': [('s', t) for t in TRI]}
    pairs = list(itertools.combinations(TRI, 2))
    for k in 'lcnoi': out[k] = [(k, a, b, s) for a, b in pairs for s in (1, -1)]
    out['C'] = [('C', a, b) for a, b in pairs]; out['N'] = [('N', a, b) for a, b in pairs]
    lin = [('t', t) for t in TRI]
    for e in itertools.combinations(range(6), 2):
        on = [t for t in TRI if set(e) <= set(t)]
        for a, b, c in itertools.permutations(on, 3):
            if a < b: lin += [('d', e, a, b, c), ('r', e, a, b, c)]
    out['lin'] = lin
    out['F'] = [('F', x, u, a, v, b) for x in TRI for u in TRI for v in TRI if x not in (u, v) and u <= v for a in (1, -1) for b in (1, -1)]
    return out


CAND = candidates()


def accepted_mine(case, r):
    try:
        if r[0] in ('t', 'd', 'r'): case.linear(r)
        else: case.row(r)
        return True
    except (TC.Bad, KeyError): return False


def accepted_repo(R, r, fast=True):
    try:
        if r[0] in ('t', 'd', 'r'): R.linear(r)
        elif r[0] == 'F' and fast:
            _, x, u, a, v, b = r; F = R.future(); RR = R.front()
            ok = lambda tt, c: F.get(tt) == c or any((tt, c, x, z) in RR or (x, z, tt, -c) in RR for z in (1, -1))
            if R.side.get(x) != 1 or x in (u, v) or not any(ok(u, z * a) and ok(v, z * b) for z in (1, -1)): return False
        else: R.get(r)
        return True
    except (TV.Bad, KeyError, ValueError): return False


def run(lines, seed, out):
    rng = random.Random(seed); ids = [int(l.split()[0]) for l in lines]; codes = arr.read_codes(DATA, ids)
    st = collections.Counter(); worst = {}
    for l in lines:
        i = int(l.split()[0]); t0 = time.time()
        try: D = DW.Drawing(l, codes[i])
        except Exception as ex: st['drawing failed'] += 1; continue
        A = D.AR.cxs(); p = list(range(6)); rng.shuffle(p)
        if CS.coherent(CS.relabel(A, p)) is None: st['no coherent orientation (case list undefined)'] += 1; continue
        for flip5 in (False, True):
            try: F = RF.RealFrame(D, p, flip5)
            except ValueError: st['degenerate frame'] += 1; continue
            hits, B = F.find_case(A); side, fut = F.content()
            if len(hits) != 1: st['my case not found'] += 1; print(i, p, flip5, 'MY CASE NOT FOUND', file=out, flush=True); continue
            ch, cs = hits[0]
            vals = {w * F.tau[c] * F.tau[a] * F.tau[b] * F.tau[d] * CS.minor_sign(F.F, (c, a, b, d)) for c, (a, b, d), w in CS.orient_triples(B)}
            if len(vals) > 1: st['drawing violates my orientation rule'] += 1; print(i, p, flip5, 'ORIENTATION RULE VIOLATED', file=out, flush=True)
            rh, cross = repo_case(A, p, F.order, F.tau, fut)
            if len(rh) != 1: st['repo case not found'] += 1; print(i, p, flip5, 'REPO CASE NOT FOUND', len(rh), file=out, flush=True); continue
            st['cases'] += 1
            mycase = TC.Case(F.order, cs); R = TV.Rows(F.order, rh[0][1], cross); V = Vals(F)
            fast = TC.Case(F.order, cs); fast.Q = lambda a, b, f=1: {('q', 0): FR.ONE}
            # the repository's derived signs on crossing lines must agree with mine and with the drawing
            for e in cross:
                Z, M = R.line(e)
                for (a, b), sg in (M or {}).items():
                    my = mycase.linesign(a, b); true = 1 if V.Q(a, b) > 0 else -1
                    if sg != true: st['REPO LINE SIGN WRONG'] += 1; print(i, p, flip5, 'repo line sign wrong', e, a, b, file=out, flush=True)
                    if my is not None and my != sg: st['line signs differ'] += 1
                    if my is None: st['repo sign not derived by me'] += 1
            for (a, b), d in mycase.lsign.items():
                true = 1 if V.Q(a, b) > 0 else -1; sg = next(iter(d.values()))
                if sg != true: st['MY LINE SIGN WRONG'] += 1; print(i, p, flip5, 'my line sign wrong', a, b, file=out, flush=True)
                st['my line signs'] += 1
            # order relations: every relation of mine and of the repository must hold at the drawing (x > y gives Q(x, y) > t_x t_y)
            for (x, a, y, b) in mycase.rel | R.front():
                v = a * b * V.Q(x, y) - V.t[x] * V.t[y]
                st['order relations'] += 1
                if v <= 0: st['ORDER RELATION FALSE'] += 1; print(i, p, flip5, 'order relation false', x, a, y, b, file=out, flush=True)
            for kind, L in CAND.items():
                for r in L:
                    am = accepted_mine(fast, r) if kind != 'N' and kind != 'i' else False
                    ar = accepted_repo(R, r)
                    if not (am or ar): continue
                    st[f'{kind} accepted mine'] += am; st[f'{kind} accepted repo'] += ar
                    if am != ar: st[f'{kind} accepted by one only ({"mine" if am else "repo"})'] += 1
                    val = semantic(r, V, V.side)
                    key = kind if kind != 'lin' else r[0]
                    if not (val > TOL * (1 + abs(val))):
                        ex = exact_value(r, F)                      # rows without tangent lengths: exact rational value
                        if ex is not None and ex > 0: st[f'small but exactly positive {key}'] += 1
                        else: st[f'VIOLATED {key}'] += 1; print(i, p, flip5, 'ROW VIOLATED', r, mpmath.nstr(val, 8), 'exact' if ex is not None else '', 'mine' if am else '', 'repo' if ar else '', file=out, flush=True)
                    rel = val / V.scale
                    worst[key] = min(worst.get(key, 1e9), float(rel))
                    # polynomial values (all linear kinds, a sample of the others)
                    if kind in ('s', 'l', 'c', 'n', 'o', 'i', 'C', 'N') or rng.random() < 0.02:
                        if am:
                            if kind == 'lin':
                                f, w = mycase.linear(r); pv = sum(V.pval(pp) * V.t[x] for x, pp in f.items())
                            else: pv = V.row(mycase.row(r)[0])
                            if abs(pv - val) > TOL * (1 + abs(val)): st[f'MY POLYNOMIAL WRONG {key}'] += 1; print(i, 'my polynomial', r, file=out, flush=True)
                            st['my polynomials evaluated'] += 1
                        if ar:
                            if kind == 'lin':
                                f, w = R.linear(r); pv = sum(V.pval(pp) * V.t[x] for x, pp in f.items())
                            else: pv = V.row(R.get(r))
                            if abs(pv - val) > TOL * (1 + abs(val)): st[f'REPO POLYNOMIAL WRONG {key}'] += 1; print(i, 'repo polynomial', r, file=out, flush=True)
                            st['repo polynomials evaluated'] += 1
            # products: random pairs of accepted linear t-inequalities of one side, and of linear rows
            lins = [r for r in CAND['lin'] if accepted_repo(R, r)]
            for _ in range(60):
                f, g = rng.choice(lins), rng.choice(lins)
                for who, obj in (('repo', R),):
                    try: Rp = obj.get(('p', f, g))
                    except TV.Bad: continue
                    val = semantic(f, V, V.side) * semantic(g, V, V.side); pv = V.row(Rp)
                    st['p products'] += 1
                    if not val > 0 or abs(pv - val) > TOL * (1 + abs(val)): st['P PRODUCT WRONG'] += 1; print(i, 'product', f, g, file=out, flush=True)
            # kinds that no file uses but the repository's checker accepts: P, V, M; the weak square rows Q2 and A2 (forms bilinear, border)
            facs = [r for r in CAND['s'] + CAND['l'] if accepted_repo(R, r)]
            quads = [r for r in CAND['C'] + CAND['N'] if accepted_repo(R, r)]
            Fs = [r for r in CAND['F'] if accepted_repo(R, r)]
            for _ in range(40):
                f, g = rng.choice(facs), rng.choice(facs)
                try: pv = V.row(R.get(('P', f, g)))
                except TV.Bad: continue
                val = semantic(f, V, V.side) * semantic(g, V, V.side); st['P products'] += 1
                if not val > 0 or abs(pv - val) > TOL * (1 + abs(val)): st['P PRODUCT WRONG'] += 1; print(i, 'P product', f, g, file=out, flush=True)
            for _ in range(20):
                f = rng.choice(facs); r2 = rng.choice(quads + Fs[:50])
                try: pv = V.row(R.get(('M', f, r2)))
                except TV.Bad: continue
                val = semantic(f, V, V.side) * semantic(r2, V, V.side); st['M products'] += 1
                if not val > 0 or abs(pv - val) > TOL * (1 + abs(val)): st['M PRODUCT WRONG'] += 1; print(i, 'M product', f, r2, file=out, flush=True)
            ins = [t for t in TRI if V.side[t] == -1]
            for _ in range(20 if ins else 0):
                u = rng.choice(ins); x, y = rng.choice(TRI), rng.choice(TRI); sg = rng.choice((1, -1))
                try: pv = V.row(R.get(('V', u, x, y, sg)))
                except TV.Bad: continue
                X = [RF.mp(a) for a in F.X[x]]; Y = [RF.mp(a) for a in F.X[y]]; U = [RF.mp(a) for a in F.X[u]]; v = [a + sg * b for a, b in zip(X, Y)]
                val = F.Qv(U, v) ** 2 - F.Qv(U, U) * F.Qv(v, v); st['V rows'] += 1
                if val < -TOL or abs(pv - val) > TOL * (1 + abs(val)): st['V ROW WRONG'] += 1; print(i, 'V row', u, x, y, sg, file=out, flush=True)
            for u in ins:
                Bm = [[V.row(R.bilinear(u, a, b)) for b in range(4)] for a in range(4)]
                for _ in range(5):
                    v = [mpmath.mpf(rng.uniform(-3, 3)) for _ in range(4)]; U = [RF.mp(a) for a in F.X[u]]
                    direct = F.Qv(U, v) ** 2 - F.Qv(U, U) * F.Qv(v, v); quad = sum(Bm[a][b] * v[a] * v[b] for a in range(4) for b in range(4)) if False else None
                    # bilinear(u, a, b) is the form of the pair of unit vectors; the row Q2 is sum v_a v_b bilinear(u, a, b)
                    qv = sum(V.row(R.bilinear(u, min(a, b), max(a, b))) * v[a] * v[b] for a in range(4) for b in range(4))
                    st['Q2 forms'] += 1
                    if direct < -TOL or abs(qv - direct) > TOL * (1 + abs(direct)): st['Q2 FORM WRONG'] += 1; print(i, 'Q2 form', u, file=out, flush=True)
            for e in cross:
                Bd = {(a, b): V.row(R.border(*sorted((a, b)))) for a in e for b in e}
                for _ in range(5):
                    c = {e[0]: mpmath.mpf(rng.uniform(-3, 3)), e[1]: mpmath.mpf(rng.uniform(-3, 3))}
                    val = sum(Bd[(a, b)] * c[a] * c[b] for a in e for b in e)
                    n = [c[e[0]] * RF.mp(F.Hn[e[0]][k]) + c[e[1]] * RF.mp(F.Hn[e[1]][k]) for k in range(4)]
                    Qm = mpmath.matrix([[RF.mp(F.Q[a][b]) for b in range(4)] for a in range(4)]); Bm = mpmath.matrix(5, 5)
                    for a in range(4):
                        for b in range(4): Bm[a, b] = Qm[a, b]
                        Bm[a, 4] = n[a]; Bm[4, a] = n[a]
                    direct = mpmath.det(Bm); st['A2 forms'] += 1
                    if direct < -TOL or abs(val - direct) > TOL * (1 + abs(direct)): st['A2 FORM WRONG'] += 1; print(i, 'A2 form', e, mpmath.nstr(val, 6), mpmath.nstr(direct, 6), file=out, flush=True)
        st['drawings'] += 1
        if st['drawings'] % 20 == 0: print('progress', dict(st), file=out, flush=True)
    return st, worst


if __name__ == '__main__':
    n, seed = int(sys.argv[1]), int(sys.argv[2]); lines = DW.read_lines(n, seed); random.Random(seed).shuffle(lines)
    st, worst = run(lines, seed, sys.stdout)
    print('RESULT', dict(st)); print('smallest relative values', {k: f'{v:.2e}' for k, v in worst.items()})
