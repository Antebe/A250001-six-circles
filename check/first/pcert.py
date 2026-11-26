"""pcert: polynomial Farkas certificates in the plane-frame gauge.
Gauge: planes of circles 0..3 are y_1..y_4 = 0, circle 4 is y_1+..+y_4 = 0, circle 5 is (a,b,c,d).y = 0 (3 moduli).
The combinatorics of all lines l_ij (order of the marked rays X_ijk) is constant on each chamber = ordering of
(0,a,b,c,d); the chamber is a simplicial cone with coordinates g_1..g_4 > 0 (consecutive differences).
All conditions are  s * Q(x, x') > 0  with x, x' polynomial in (g, lambda)  (lambda_p > 0: position of a point between
the two vertices of a pair whose vertices lie in one arc).  Certificate: polynomials sigma_m with nonnegative
coefficients in (g, lambda), not all zero, with  sum_m sigma_m s_m sym(x_m x'_m^T) = 0  identically.
Then no (g, lambda, Q) satisfies the conditions (feasibility is open, the sigma_m vanish nowhere on an open set).
usage: pcert.py N DG DL < ids
"""
import sys, itertools, math, os, time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
sys.path.insert(0, 'work_qlp')
import qlp

IDX = qlp.IDX
VERT = os.environ.get('VERT') == '1'
OWN = os.environ.get('OWN') == '1'
RCS = os.environ.get('RCS') == '1'
FOREIGN = int(os.environ.get('FOREIGN', '0'))
FDL = int(os.environ.get('FDL', '0'))
NCW = [Fraction(x) for x in os.environ.get('NCW', '1').split(',')]
NCS = [Fraction(x) for x in os.environ.get('NCS', '').split(',') if x]


def padd(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        v = r.get(k, 0) + c * v
        if v: r[k] = v
        else: r.pop(k, None)
    return r


def mmul(k1, k2):
    if not k1: return k2
    if not k2: return k1
    d = dict(k1)
    for v, e in k2: d[v] = d.get(v, 0) + e
    return tuple(sorted(d.items()))


def pmul(p, q):
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = mmul(k1, k2); v = r.get(k, 0) + v1 * v2
            if v: r[k] = v
            else: r.pop(k, None)
    return r


def peval(p, pt): return sum(v * math.prod((pt[x] if x < len(pt) else 1.0) ** e for x, e in k) for k, v in p.items())


def det3(M):
    t = lambda a, b, c: pmul(pmul(M[0][a], M[1][b]), M[2][c])
    r = {}
    for (a, b, c), s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((1, 0, 2), -1), ((2, 1, 0), -1)): r = padd(r, t(a, b, c), s)
    return r


class Frame:
    def __init__(s, N, order, nlam):
        """order: tuple, a permutation of (0,1,2,3,4) = positions of the symbols (0,a,b,c,d) in increasing order"""
        s.N = N; s.nv = (4 if N == 6 else 0) + nlam; s.ng = 4 if N == 6 else 0
        one = {(): 1}; zero = {}
        s.one = one
        H = [[one if c == r else zero for c in range(4)] for r in range(4)] + [[one] * 4]
        if N == 6:
            pos = {sym: t for t, sym in enumerate(order)}          # symbol 0 is "0", 1..4 are a..d
            row = []
            for sym in range(1, 5):
                p = {}
                lo, hi = sorted((pos[0], pos[sym])); sg = 1 if pos[sym] > pos[0] else -1
                for t in range(lo + 1, hi + 1): p[((t - 1, 1),)] = sg
                row.append(p)
            H.append(row)
        s.H = H; s.X = {}
        for tri in itertools.combinations(range(N), 3):
            M = [H[t] for t in tri]
            s.X[tri] = [{k: v * (-1) ** l for k, v in det3([[M[r][c] for c in range(4) if c != l] for r in range(3)]).items()} for l in range(4)]

    def lam(s, t): return {((s.ng + t, 1),): 1}

    def Hnum(s, g): return np.array([[peval(p, list(g)[:s.ng]) for p in row] for row in s.H])

    def Xnum(s, tri, g): return np.array([peval(p, list(g)[:s.ng]) for p in s.X[tri]])


def describe(T, Fr, g, tau, orient):
    """rows [(sign, vecA, vecB)], vec = tuple of (lam index or -1, triple, sign); None if inconsistent.
    orient: dict pair -> 0/1 for pairs separated by all other planes (filled with the pairs met)"""
    N = T['N']; H = Fr.Hnum(g); H = H / np.linalg.norm(H, axis=1)[:, None]; G = qlp.geom(H)
    def desc(ray, i, j):
        tri = tuple(sorted((i, j, ray[1]))); return (tri, 1 if np.dot(ray[2], Fr.Xnum(tri, g)) > 0 else -1)
    rows = []; inside = {}; insv = []; li = 0; four = []; verts = []
    for (i, j), vs in sorted(T['pairs'].items()):
        B, oth, rays, arcs = G[(i, j)]; nr = len(rays)
        tgt = [tuple(tau[k] * s[k] for k in oth) for s in vs]
        if tgt[0] not in arcs or tgt[1] not in arcs: return None
        a0 = arcs.index(tgt[0]); a1 = arcs.index(tgt[1])
        K = [k for k in oth if vs[0][k] != vs[1][k]]; ins = []
        if a0 != a1:
            f = [(a0 + 1 + t) % nr for t in range((a1 - a0) % nr)]; b = [(a1 + 1 + t) % nr for t in range((a0 - a1) % nr)]
            if len(K) < len(oth): ins = f if len(f) == len(K) else b
            else: four.append((i, j)); ins = b if orient.get((i, j), 0) else f
            if sorted(rays[r][1] for r in ins) != sorted(K): return None
        elif K: return None
        insk = set()
        for r in ins:
            k = rays[r][1]; insk.add(k); tri, sg = desc(rays[r], i, j)
            if tri in inside and inside[tri] != sg: return None
            if tri not in inside: inside[tri] = sg; insv.append(((-1, tri, sg),)); rows.append((-1, insv[-1], insv[-1]))
        for k in oth:
            if k not in insk:
                tri = tuple(sorted((i, j, k))); v = ((-1, tri, 1),); rows.append((1, v, v))
        if VERT and a0 != a1:
            for a in (a0, a1):
                P = desc(rays[a], i, j); R = desc(rays[(a + 1) % nr], i, j)
                verts.append(((-1,) + P, (li,) + R)); li += 1
        if a0 == a1:
            P = desc(rays[a0], i, j); R = desc(rays[(a0 + 1) % nr], i, j)
            rows.append((-1, ((-1,) + P,), ((-1,) + R,)))
            if VERT:
                verts.append(((-1,) + P, (li,) + R)); verts.append(((-1,) + P, (li,) + R, (li + 1,) + R)); li += 2
            else:
                y = ((-1,) + P, (li,) + R); li += 1; insv.append(y); rows.append((-1, y, y))
    for (i, j) in T['non']:
        B, oth, rays, arcs = G[(i, j)]; nr = len(rays)
        for t in range(nr // 2):
            P = desc(rays[t], i, j); R = desc(rays[t + 1], i, j)
            v = ((-1,) + P,); rows.append((1, v, v))
            for w in NCW:
                y = ((-1,) + P, (-1, R[0], R[1] * w)) if w != 1 else ((-1,) + P, (-1,) + R); rows.append((1, y, y))
            for w in NCS:                               # samples scaled by ratios of frame variables (all > 0): P u_a + w R u_b
                for a in range(4):
                    for b in range(4):
                        if a != b: y = (({((a, 1),): 1},) + P, ({((b, 1),): 1}, R[0], R[1] * w)); rows.append((1, y, y))
    for a in range(len(insv)):
        for b in range(a + 1, len(insv)): rows.append((-1, insv[a], insv[b]))
    if RCS:
        for a in range(len(insv)):
            for b in range(a + 1, len(insv)):
                u = insv[a] + tuple(((l, li) if isinstance(l, int) else l + (li,), tri, -sg) for l, tri, sg in insv[b]); li += 1
                rows.append((1, u, u))
    for a, v in enumerate(verts):
        rows.append((0, v, v))
        for x in insv: rows.append((-1, v, x))
        for w in verts[a + 1:]: rows.append((-1, v, w))
    seen = set(); out = []
    for r in rows:
        if any(isinstance(t[0], dict) for t in r[1]): out.append(r); continue
        key = (r[0], frozenset((r[1], r[2])))
        if key not in seen: seen.add(key); out.append(r)
    return out, four, li


def vec_poly(Fr, vec):
    out = [{} for _ in range(4)]
    for li, tri, sg in vec:
        c = Fr.one
        for t in (() if isinstance(li, dict) else (li,) if isinstance(li, int) else li):
            if t >= 0: c = pmul(c, Fr.lam(t))
        if isinstance(li, dict): c = li                       # general polynomial coefficient (sig3)
        for l in range(4): out[l] = padd(out[l], pmul(c, Fr.X[tri][l]), sg)
    return out


def comps(vs, d, cap):
    """sparse monomials over the variables vs with total degree <= d, each exponent <= cap"""
    if not vs: yield (); return
    for e in range(min(d, cap) + 1):
        for rest in comps(vs[1:], d - e, cap): yield (((vs[0], e),) if e else ()) + rest


def monos(Fr, dg, dl, own):
    gs = list(comps(list(range(Fr.ng)), dg, 99))
    lv = list(range(Fr.ng, Fr.nv))
    if OWN:
        ls = list(comps(sorted(own), dl, 2))
        for fe in range(1, FOREIGN + 1): ls += [mmul(l, ((t, fe),)) for l in comps(sorted(own), FDL, 2) for t in lv if t not in own]
    else: ls = list(comps(lv, dl, 2))
    return [mmul(a, b) for a in gs for b in ls]


def certify(Fr, rows, DG, DL, only=None, interior=0.0):
    """LP: find c >= 0, sum = 1, with sum c_{m,mu} s_m mu M_m = 0.  returns (status, nvar, neq, solution list)
    only: restrict to these row indices.  interior > 0: instead of a vertex, a point with as many multipliers as possible >= interior / ncols
    (maximise sum_j min(c_j, delta)); the solution list is sorted by decreasing scaled value"""
    cols = []; eq = {}; data = []; ri = []; ci = []
    for m, (s, va, vb) in enumerate(rows):
        if only is not None and m not in only: continue
        x = vec_poly(Fr, va); y = x if vb is va or vb == va else vec_poly(Fr, vb)
        M = []
        for a, b in IDX:
            p = pmul(x[a], y[b])
            if a != b: p = padd(p, pmul(x[b], y[a]))
            M.append(p)
        dg = max((sum(e for v, e in k if v < Fr.ng) for p in M for k in p), default=0); dl = max((sum(e for v, e in k if v >= Fr.ng) for p in M for k in p), default=0)
        if dg > DG: continue
        own = {v for p in M for k in p for v, e in k if v >= Fr.ng}
        ml = monos(Fr, DG - dg, max(0, DL - dl), own)
        for mu in ml:
          for ss in ((s,) if s else (1, -1)):
            col = len(cols); cols.append((m, mu))
            for e, p in enumerate(M):
                for k, v in p.items():
                    key = (e, mmul(k, mu))
                    r = eq.setdefault(key, len(eq)); ri.append(r); ci.append(col); data.append(float(ss * v))
    n = len(cols); ne = len(eq)
    A = sp.csc_matrix((data, (ri, ci)), shape=(ne, n)); cs = np.ones(n)          # cs: total column scaling, true multiplier = cs * x
    if getattr(Fr, 'vscale', None) is not None and os.environ.get('VSC', '1') == '1':      # frame variables rescaled to generators of coordinate sum 1: row of monomial u^alpha times vscale^-alpha
        rs = np.ones(ne)
        for (e, k), r in eq.items():
            for v, ex in k:
                if v < Fr.ng: rs[r] /= float(Fr.vscale[v]) ** ex
        A = (sp.diags(rs) @ A).tocsc()
    for _ in range(int(os.environ.get('ROWEQ', '0'))):                   # row/column equilibration (subcones with large integer generators)
        rm = np.maximum(abs(A).max(axis=1).toarray().ravel(), 1e-300); A = (sp.diags(1 / np.sqrt(rm)) @ A).tocsc()
        cm = np.maximum(abs(A).max(axis=0).toarray().ravel(), 1e-300); A = (A @ sp.diags(1 / np.sqrt(cm))).tocsc(); cs /= np.sqrt(cm)
    cm = np.maximum(abs(A).max(axis=0).toarray().ravel(), 1e-300); A = (A @ sp.diags(1 / cm)).tocsr(); cs /= cm   # columns scaled to max 1
    A = sp.vstack([A, sp.csr_matrix(np.array([[1.0 if rows[m][0] else 0.0 for m, mu in cols]]))]); b = np.zeros(ne + 1); b[-1] = 1
    if interior:
        ineq = np.array([1.0 if rows[m][0] else 0.0 for m, mu in cols]); dl = interior / max(1.0, ineq.sum())
        res = linprog(np.concatenate([np.zeros(n), -ineq]), A_eq=sp.hstack([A, sp.csr_matrix((ne + 1, n))]).tocsr(), b_eq=b, A_ub=sp.hstack([-sp.identity(n), sp.identity(n)]).tocsr(), b_ub=np.zeros(n),
                      bounds=[(0, None)] * n + [(0, dl * w) for w in ineq], method=os.environ.get('LPM', 'highs'), options={'time_limit': float(os.environ.get('TL', '30')), 'primal_feasibility_tolerance': float(os.environ.get('PFT', '1e-7')), 'dual_feasibility_tolerance': float(os.environ.get('PFT', '1e-7'))})
        sol = [(cols[t], res.x[t] * cs[t]) for t in np.argsort(-res.x[:n]) if res.x[t] > float(os.environ.get('XTHI', '1e-13'))] if res.status == 0 else None     # largest first: exact.rationalize pivots on the leading columns
        return res.status, n, ne, sol
    res = linprog(np.zeros(n), A_eq=A, b_eq=b, bounds=(0, None), method=os.environ.get('LPM', 'highs'), options={'time_limit': float(os.environ.get('TL', '30')), 'primal_feasibility_tolerance': float(os.environ.get('PFT', '1e-7')), 'dual_feasibility_tolerance': float(os.environ.get('PFT', '1e-7'))})
    sol = [(cols[t], res.x[t] * cs[t]) for t in np.argsort(-res.x) if res.x[t] > float(os.environ.get('XTH', '1e-9'))] if res.status == 0 else None
    return res.status, n, ne, sol


def cases(T):
    """consistent (order, tau, orient) cases with their rows"""
    N = T['N']; rng = np.random.default_rng(0)
    orders = list(itertools.permutations(range(5))) if N == 6 else [None]
    four = [p for p, vs in sorted(T['pairs'].items()) if all(vs[0][k] != vs[1][k] for k in vs[0])]
    for order in orders:
        F0 = Frame(N, order, 0); g = rng.uniform(0.5, 2.0, size=4)
        for tau in [(1,) + t for t in itertools.product((1, -1), repeat=N - 1)]:
            for bits in itertools.product((0, 1), repeat=len(four)):
                r = describe(T, F0, g, tau, dict(zip(four, bits)))
                if r is not None: yield order, tau, bits, Frame(N, order, r[2]), r[0]


def run(T, DG, DL, verbose=False):
    """True if every consistent case has a certificate; also returns the case list"""
    out = []; ok = True
    for order, tau, bits, Fr, rows in cases(T):
        st, n, ne, sol = certify(Fr, rows, DG, DL)
        out.append((order, tau, bits, len(rows), n, ne, st))
        if st != 0:
            ok = False
            if not verbose: break
    return ok, out


if __name__ == '__main__':
    import hyp_lp
    N = int(sys.argv[1]); DG = int(sys.argv[2]); DL = int(sys.argv[3])
    ids = [int(x.split()[-1] if os.environ.get('LAST') else x.split()[0]) for x in sys.stdin if x.strip()]
    B = hyp_lp.blocks(ids, N)
    for i in ids:
        t0 = time.time(); T = qlp.tdata(B[i]); ok, out = run(T, DG, DL, verbose=os.environ.get('V') == '1')
        print(i, B[i]['V'], 'PROVED' if ok else 'open', 'cases', len(out), 'certified', sum(o[-1] == 0 for o in out),
              'maxvars', max((o[4] for o in out), default=0), f'{time.time() - t0:.0f}s', flush=True)
