"""hyp_lp: hyperbolic-distance LP (necessary condition for circularizability).

Fix disks D_0..D_{N-1} (side 1 of the S records).  For crossing circles i, j let rho_ij = log tan(a/2), a = interior
angle of the lens D_i n D_j (symmetric).  Slice by a circle c: both sides of c are hyperbolic planes, a circle i
crossing c is a hypercycle at signed offset +-rho_ic of the geodesic g_i over its chord.  For i, j crossing c with
unlinked chords let u = (offset of i towards g_j) + (offset of j towards g_i), measured in D_c, and
d = dist(g_i, g_j) > 0.  Then  i, j cross inside D_c  <=>  u > d;   cross outside D_c  <=>  u < -d;
disjoint  <=>  |u| < d.
Valid inequalities for the distances of pairwise disjoint geodesics of one slice:
  separation      y separates x from z                 =>  d_xz >= d_xy + d_yz
  crossing lemma  a, b, c, e convex, in cyclic order   =>  d_ac + d_be >= d_ab + d_ce,  d_ac + d_be >= d_bc + d_ea
The system is a cone, so strict inequalities are normalised to slack 1.  LP infeasible => not circularizable.
usage: python3.13 hyp_lp.py [n=6] < ids        env SLICES=sep|all (default all = joint LP with shared rho)
output: id V status(INF|feas) [slice]
"""
import sys, os, subprocess, itertools
import numpy as np
from scipy.optimize import linprog

DISKS = os.environ.get('DISKS', '1') == '1'
INHOM = False
LOG2 = 0.6931471805599453
VERTS = os.environ.get('VERTS', '0') == '1'
H3 = os.environ.get('H3', '0') == '1'      # 3D plane distances of non-crossing pairs


def blocks(ids, n=6):
    inp = ''.join(f'{i}\n' for i in ids)
    out = subprocess.run(['./angdump4', str(n)], input=inp, capture_output=True, text=True).stdout
    res = {}; cur = None
    for ln in out.splitlines():
        p = ln.split()
        if not p: continue
        if p[0] == 'A': cur = {'id': int(p[1]), 'N': int(p[2]), 'V': int(p[3]), 'C': {}, 'X': {}, 'S': {}}
        elif p[0] == 'C': cur['C'][int(p[1])] = [int(x) for x in p[2:]]
        elif p[0] == 'X': cur['X'][int(p[1])] = (int(p[2]), int(p[3]))
        elif p[0] == 'S': cur['S'][(int(p[1]), int(p[2]))] = int(p[3])
        elif p[0] == 'E': res[cur['id']] = cur
    return res


class LP:
    def __init__(self):
        self.var = {}; self.rows = []          # rows: (dict var->coef, rhs, tag)   sum >= rhs

    def v(self, name):
        if name not in self.var: self.var[name] = len(self.var)
        return self.var[name]

    def ge(self, terms, rhs, tag):
        d = {}
        for c, name in terms:
            k = self.v(name); d[k] = d.get(k, 0) + c
        self.rows.append((d, rhs, tag))

    def solve(self):
        n = len(self.var); m = len(self.rows)
        if m == 0: return True, None
        A = np.zeros((m, n)); b = np.zeros(m)
        for r, (d, rhs, tag) in enumerate(self.rows):
            for k, c in d.items(): A[r, k] = -c
            b[r] = -rhs
        bounds = [(0, None) if name[0] in 'dDR' else (None, None) for name in self.var]
        res = linprog(np.zeros(n), A_ub=A, b_ub=b, bounds=bounds, method='highs')
        return res.status == 0, res


def slice_rows(A, c, L):
    """rows of the slice by circle c added to L"""
    X = A['X']; S = A['S']; cyc = A['C'][c]; m = len(cyc)
    pos = {}
    for t, v in enumerate(cyc):
        i, j = X[v]; o = j if i == c else i
        pos.setdefault(o, []).append(t)
    oth = sorted(pos)
    if len(oth) < 2: return
    pv = {}
    for v, (i, j) in X.items(): pv.setdefault((min(i, j), max(i, j)), []).append(v)
    inner = {}                       # is the inner arc (positions p0+1..p1-1) inside D_i ?
    for i in oth:
        p0, p1 = pos[i]
        if p1 - p0 > 1: inner[i] = S[(cyc[p0 + 1], i)] == 1
        else: inner[i] = S[(cyc[(p1 + 1) % m], i)] == 0
    def within(i, j):                # both endpoints of j in the inner arc of i (None if linked)
        p0, p1 = pos[i]; a = [p0 < q < p1 for q in pos[j]]
        return None if a[0] != a[1] else a[0]
    rho = lambda i: ('r', min(i, c), max(i, c))
    dv = lambda i, j: ('d', c, min(i, j), max(i, j))
    unl = {}
    for i, j in itertools.combinations(oth, 2):
        w = within(i, j)
        if w is None: continue
        unl[(i, j)] = unl[(j, i)] = True
        # offset of i towards g_j: +rho if alpha_i is the arc away from j
        si = 1 if (inner[i] != w) else -1
        sj = 1 if (inner[j] != within(j, i)) else -1
        u = [(si, rho(i)), (sj, rho(j))]; nu = [(-si, rho(i)), (-sj, rho(j))]
        vs = pv.get((i, j), [])
        tag = ('pair', c, i, j)
        if vs:
            ins = [S[(v, c)] for v in vs]
            assert ins[0] == ins[1], 'unlinked pair crossing on both sides'
            if ins[0] == 1: L.ge(u + [(-1, dv(i, j))], 1, tag)
            else: L.ge(nu + [(-1, dv(i, j))], 1, tag)
            if INHOM:   # delta <= |u| - 2 s_i s_j rho_ij + log 2   (exact, inhomogeneous: bounded LPs only)
                rij = ('r', min(i, j), max(i, j))
                L.ge((u if ins[0] == 1 else nu) + [(-2 * si * sj, rij), (-1, dv(i, j))], -LOG2, ('inh', c, i, j))
        else:
            L.ge(nu + [(1, dv(i, j))], 1, tag); L.ge(u + [(1, dv(i, j))], 1, tag)
            if H3: L.ge([(1, dv(i, j)), (-1, ('H', min(i, j), max(i, j)))], 0, ('h3slice', c, i, j))
    if DISKS:
        # circles k not crossing c: hyperbolic disks B_k (centre p_k, radius R_kc) on their side of c
        non = [k for k in range(A['N']) if k != c and k not in pos and A['C'][k]]
        side = {k: S[(A['C'][k][0], c)] for k in non}             # 1: k inside D_c
        Rv = lambda k: ('R', min(k, c), max(k, c))
        sv = lambda k, i: ('s', c, k, i)                           # signed distance of p_k to the half-plane over alpha_i
        for k in non:
            sg = 1 if side[k] == 1 else -1                         # offset of hypercycle i on the side of k: sg * rho_ic
            L.ge([(1, Rv(k))], 1, ('rad', c, k))
            for i in oth:
                tag = ('disk', c, k, i)
                if (min(i, k), max(i, k)) in pv:                   # |s - r| < R
                    L.ge([(1, Rv(k)), (-1, sv(k, i)), (sg, rho(i))], 1, tag)
                    L.ge([(1, Rv(k)), (1, sv(k, i)), (-sg, rho(i))], 1, tag)
                elif S[(A['C'][k][0], i)] == 1:                    # B_k inside D_i: s + R < r
                    L.ge([(sg, rho(i)), (-1, sv(k, i)), (-1, Rv(k))], 1, tag)
                else:                                              # B_k outside D_i: s - R > r
                    L.ge([(-sg, rho(i)), (1, sv(k, i)), (-1, Rv(k))], 1, tag)
            for i, j in itertools.combinations(oth, 2):
                w = within(i, j)
                if w is None: continue
                si = 1 if (inner[i] != w) else -1
                sj = 1 if (inner[j] != within(j, i)) else -1
                L.ge([(si, sv(k, i)), (sj, sv(k, j)), (-1, dv(i, j))], 0, ('ptri', c, k, i, j))
        for k, l in itertools.combinations(non, 2):
            if side[k] != side[l]: continue
            Dv = ('D', c, k, l); tag = ('dd', c, k, l)
            if (k, l) in pv:
                L.ge([(1, Rv(k)), (1, Rv(l)), (-1, Dv)], 1, tag)
                L.ge([(1, Dv), (-1, Rv(k)), (1, Rv(l))], 1, tag); L.ge([(1, Dv), (1, Rv(k)), (-1, Rv(l))], 1, tag)
            else:
                vc = cyc[0]
                kin = S[(A['C'][k][0], l)] != S[(vc, l)]           # k inside B_l
                lin = S[(A['C'][l][0], k)] != S[(vc, k)]           # l inside B_k
                assert not (kin and lin)
                if kin: L.ge([(1, Rv(l)), (-1, Rv(k)), (-1, Dv)], 1, tag)
                elif lin: L.ge([(1, Rv(k)), (-1, Rv(l)), (-1, Dv)], 1, tag)
                else: L.ge([(1, Dv), (-1, Rv(k)), (-1, Rv(l))], 1, tag)
            for i in oth:
                L.ge([(1, Dv), (1, sv(k, i)), (-1, sv(l, i))], 0, ('lip', c, k, l, i))
                L.ge([(1, Dv), (-1, sv(k, i)), (1, sv(l, i))], 0, ('lip', c, k, l, i))
        for k, l, q in itertools.combinations(non, 3):
            if side[k] == side[l] == side[q]:
                d1, d2, d3 = ('D', c, k, l), ('D', c, l, q), ('D', c, k, q)
                for x, y, z in ((d1, d2, d3), (d1, d3, d2), (d2, d3, d1)):
                    L.ge([(1, x), (1, y), (-1, z)], 0, ('tri', c, k, l, q))
    if VERTS:
        # vertices v = i n j with i, j crossing c: point on side e of c with known signed distances to g_i, g_j.
        # tau_k = signed distance to g_k, positive towards the inner arc of k;  D_k n side e = {tau_k >= -e rho_kc}
        # if inner[k] else {tau_k <= e rho_kc};  disjoint g_k, g_l: (tau_k towards l) + (tau_l towards k) >= d_kl
        for v, (i, j) in X.items():
            if c in (i, j) or i not in pos or j not in pos: continue
            e = 1 if S[(v, c)] == 1 else -1
            def tau(k):
                if k in (i, j): return [(-e if inner[k] else e, rho(k))]
                return [(1, ('t', c, v, k))]
            for k in oth:
                if k in (i, j): continue
                ins = S[(v, k)] == 1; tg = ('vside', c, v, k)
                if inner[k]: L.ge(tau(k) + [(e, rho(k))] if ins else [(-x, y) for x, y in tau(k)] + [(-e, rho(k))], 1, tg)
                else: L.ge([(-x, y) for x, y in tau(k)] + [(e, rho(k))] if ins else tau(k) + [(-e, rho(k))], 1, tg)
            for k, l in itertools.combinations(oth, 2):
                if (k, l) not in unl or (k in (i, j) and l in (i, j)): continue
                wk = 1 if within(k, l) else -1; wl = 1 if within(l, k) else -1
                L.ge([(wk * x, y) for x, y in tau(k)] + [(wl * x, y) for x, y in tau(l)] + [(-1, dv(k, l))], 0, ('vtri', c, v, k, l))
    sep = lambda y, x, z: within(y, x) != within(y, z)          # y separates x from z
    for x, y, z in itertools.combinations(oth, 3):
        if not ((x, y) in unl and (y, z) in unl and (x, z) in unl): continue
        for (a, b, e) in ((x, y, z), (y, x, z), (x, z, y)):       # middle element b
            if sep(b, a, e): L.ge([(1, dv(a, e)), (-1, dv(a, b)), (-1, dv(b, e))], 0, ('sep', c, a, b, e))
    for q in itertools.combinations(oth, 4):
        if any((x, y) not in unl for x, y in itertools.combinations(q, 2)): continue
        if any(sep(y, x, z) for y in q for x, z in itertools.combinations([t for t in q if t != y], 2)): continue
        a, b, e, f = sorted(q, key=lambda i: pos[i][0])
        L.ge([(1, dv(a, e)), (1, dv(b, f)), (-1, dv(a, b)), (-1, dv(e, f))], 0, ('cross', c, a, b, e, f))
        L.ge([(1, dv(a, e)), (1, dv(b, f)), (-1, dv(b, e)), (-1, dv(f, a))], 0, ('cross', c, a, b, e, f))


def h3_rows(A, L):
    """plane P_k separates P_i, P_j (k disjoint from both, i and j on opposite sides of C_k):
    dist(P_i, P_j) >= dist(P_i, P_k) + dist(P_k, P_j)"""
    N = A['N']; X = A['X']; S = A['S']
    cr = {tuple(sorted(ij)) for ij in X.values()}
    for i in range(N):
        for j in range(i + 1, N):
            if (i, j) not in cr and A['C'][i] and A['C'][j]: L.ge([(1, ('H', i, j))], 1, ('h3pos', i, j))
    def side(i, k): return S[(A['C'][i][0], k)]          # 1: circle i inside D_k (i, k non-crossing)
    for k in range(N):
        for i, j in itertools.combinations(range(N), 2):
            if k in (i, j) or not (A['C'][i] and A['C'][j] and A['C'][k]): continue
            if (min(i, k), max(i, k)) in cr or (min(j, k), max(j, k)) in cr: continue
            if side(i, k) != side(j, k):
                H = lambda a, b: ('H', min(a, b), max(a, b))
                L.ge([(1, H(i, j)), (-1, H(i, k)), (-1, H(k, j))], 0, ('h3sep', i, k, j))


def test(A, mode='all'):
    N = A['N']
    if mode == 'sep':
        for c in range(N):
            L = LP(); slice_rows(A, c, L)
            ok, res = L.solve()
            if not ok: return False, c
        return True, None
    L = LP()
    for c in range(N): slice_rows(A, c, L)
    if H3: h3_rows(A, L)
    ok, res = L.solve()
    return ok, 'joint'


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    mode = os.environ.get('SLICES', 'all')
    ids = [int(x.split()[0]) for x in sys.stdin if x.strip()]
    B = blocks(ids, n)
    for i in ids:
        ok, info = test(B[i], mode)
        print(i, B[i]['V'], 'feas' if ok else 'INF', info if not ok else '', flush=True)
