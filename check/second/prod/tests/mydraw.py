"""mydraw: a stored drawing (data/wit_6.txt: six circles x y r in the plane) put into the projective frame of a gauge, exactly.
1. rigorous crossing sequences (../../tools/geom.py, ball arithmetic), the map of the drawing (port of amap.h from_sequences),
   an isomorphism to the map of the code (canonical BFS labellings, port of amap.h code_from): curve w(k) of the drawing for curve k of
   the code, and for every circle whether the 'disc' of the code (side without face 0) is the inside of the drawn circle;
2. the circles as linear forms F on R^{3,1} (stereographic model p = (2u, 2v, s-1, s+1), s = u^2+v^2, F < 0 inside the plane disc),
   Q = diag(1,1,1,-1), future = p_4 > 0;
3. the frame of a gauge p (code curve k is plane p[k]): coordinates y with H_j = e_j (j < 4), H_4 = (1,1,1,1), H_5 = lam * (a,b,c,d),
   lam = +-1, the chamber and the gaps, the signs tau (tau_0 = 1, the other nappe called future if needed), the quadric in y."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, os, itertools
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(SIX + '/check/second/tools'))
import geom
import myarr, myframe

# ---------- maps (port of amap.h) ----------
def rot(d, o): return (d & ~3) | ((d + o) & 3)

def from_sequences(seq):
    """seq[a] = [(j, t)], t = 0: circle a (counterclockwise) enters the disc of j, 1: leaves.  returns (V, e, dart_circle, vkeys)"""
    n = len(seq); vid = {}
    def vkey(a, b, t):
        i, j = min(a, b), max(a, b); which = t if a == i else 1 - t; return (i, j, which)
    for a in range(n):
        for (j, t) in seq[a]:
            k = vkey(a, j, t)
            if k not in vid: vid[k] = len(vid)
    V = len(vid); e = [-1] * (4 * V)
    def dart(a, b, t, forward):
        k = vkey(a, b, t); v = vid[k]; i, which = k[0], k[2]; small = (a == i)
        pos = (1 if small else 0) if which == 0 else (0 if small else 1)
        if not forward: pos += 2
        return 4 * v + pos
    for a in range(n):
        L = len(seq[a])
        for t in range(L):
            p, q = seq[a][t], seq[a][(t + 1) % L]
            x = dart(a, p[0], p[1], True); y = dart(a, q[0], q[1], False)
            assert e[x] < 0 and e[y] < 0; e[x] = y; e[y] = x
    assert all(x >= 0 for x in e)
    circ = [None] * (4 * V)
    for (i, j, which), v in vid.items():
        for pos in range(4):
            on_i = (pos % 2 == 1) if which == 0 else (pos % 2 == 0)
            circ[4 * v + pos] = i if on_i else j
    return V, e, circ, {v: k for k, v in vid.items()}

def code_from(V, e, d0, o):
    lab = [-1] * V; ent = [-1] * V; order = []; code = []
    lab[d0 >> 2] = 0; ent[d0 >> 2] = d0; order.append(d0 >> 2)
    l = 0
    while l < len(order):
        a = ent[order[l]]
        for t in range(4):
            x = rot(a, (o * t) & 3); y = e[x]; w = y >> 2
            if lab[w] < 0: lab[w] = len(order); ent[w] = y; order.append(w)
            rel = ((y - ent[w]) & 3) if o == 1 else ((ent[w] - y) & 3)
            code.append(lab[w] * 4 + rel)
        l += 1
    return (tuple(code) if len(order) == V else None), ent, order

def canon_flag(V, e):
    best = None; bf = None
    for d0 in range(4 * V):
        for o in (1, 3):
            c, _, _ = code_from(V, e, d0, o)
            if c is None: return None, None
            if best is None or c < best: best = c; bf = (d0, o)
    return best, bf

def isomorphism(V1, e1, V2, e2):
    """dart map phi from map 1 to map 2 (None if not isomorphic)"""
    c1, f1 = canon_flag(V1, e1); c2, f2 = canon_flag(V2, e2)
    if c1 is None or c2 is None or c1 != c2: return None
    _, ent1, ord1 = code_from(V1, e1, *f1); _, ent2, ord2 = code_from(V2, e2, *f2); phi = {}
    for l in range(V1):
        for t in range(4): phi[rot(ent1[ord1[l]], (f1[1] * t) & 3)] = rot(ent2[ord2[l]], (f2[1] * t) & 3)
    return phi

# ---------- the drawing ----------
def parse_line(ln):
    p = ln.split(); idx = int(p[0]); vals = p[1:]; assert len(vals) == 18
    ints = geom.ints_exact(vals)                      # a common power of two: a similarity of the plane
    return idx, [tuple(ints[3 * c:3 * c + 3]) for c in range(6)]

def match(arr, circ):
    """(w, inside): w[k] = drawn circle of code curve k; inside[k] = True if the disc of curve k (code) is the inside of the drawn circle"""
    o, why = geom.seqs(circ)
    if o is None: raise ValueError('sequences: ' + str(why))
    seq = [[(j, 0 if t == 'E' else 1) for j, t in c] for c in o]
    V2, e2, circ2, vk2 = from_sequences(seq)
    phi = isomorphism(arr.V, arr.tw, V2, e2)
    if phi is None: raise ValueError('drawing is not isomorphic to the code')
    w = {}
    for d in range(4 * arr.V):
        k = arr.cid[d]; c = circ2[phi[d]]
        if w.setdefault(k, c) != c: raise ValueError('curve map inconsistent')
    assert sorted(w.values()) == list(range(6))
    sd = geom.sides(circ)                                  # (i, j) -> [side dict of 'i enters j' point, of the other]; -1 inside
    inside = {}
    for v1 in range(arr.V):
        v2 = phi[4 * v1] >> 2; i, j, which = vk2[v2]; side2 = sd[(i, j)][which]
        for k in range(6):
            if k in arr.X[v1]: continue
            s_t = arr.S[(v1, k)]; s_w = -side2[w[k]]          # +1 = inside the drawn circle
            val = (s_t == s_w)
            if inside.setdefault(k, val) != val: raise ValueError('disc assignment inconsistent')
    return w, inside

def forms(circ):
    """integer forms F_c with F < 0 inside the drawn circle c (twice the stereographic form)"""
    out = []
    for a, b, r in circ:
        c0 = a * a + b * b - r * r; out.append([-2 * a, -2 * b, 1 - c0, 1 + c0])
    return out

def solve4(A, b):
    """x with sum_j x_j A[j] = b (A: 4 rows), exact"""
    M = [[Fraction(A[j][r]) for j in range(4)] + [Fraction(b[r])] for r in range(4)]
    for c in range(4):
        piv = next(r for r in range(c, 4) if M[r][c] != 0); M[c], M[piv] = M[piv], M[c]
        for r in range(4):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[r][4] / M[r][r] for r in range(4)]

def inv4(M):
    n = 4; A = [[Fraction(M[r][c]) for c in range(n)] + [Fraction(int(r == c)) for c in range(n)] for r in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[piv] = A[piv], A[c]
        p = A[c][c]; A[c] = [x / p for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]

J = [1, 1, 1, -1]

class Framed:
    """the drawing in the frame of gauge p with lam = +-1"""
    def __init__(self, arr, circ, w, inside, p, lam):
        F = forms(circ); pinv = {p[k]: k for k in range(6)}
        G = [F[w[pinv[j]]] for j in range(6)]
        beta = solve4(G[:4], G[4]); gam = solve4(G[:4], G[5])
        assert all(x != 0 for x in beta + gam)
        vals = [lam * gm / bt for gm, bt in zip(gam, beta)]
        allv = [Fraction(0)] + vals; assert len(set(allv)) == 5
        order = tuple(sorted(range(5), key=lambda s: allv[s])); gaps = [allv[order[t + 1]] - allv[order[t]] for t in range(4)]
        assert myframe.h5(order, gaps) == vals
        self.order, self.gaps, self.vals = order, gaps, vals
        Mrows = [[beta[j] * x for x in G[j]] for j in range(4)]; self.M = Mrows; Mi = inv4(Mrows); self.Mi = Mi
        mu = list(beta) + [Fraction(1), Fraction(lam)]
        tau = []
        for j in range(6):
            k = pinv[j]; eps = -1 if inside[k] else 1          # o_k = eps * F is positive on the disc of the code
            tau.append((1 if mu[j] > 0 else -1) * eps)
        self.flip = tau[0] == -1
        if self.flip: tau = [-t for t in tau]
        self.tau = tuple(tau)
        # Q in y: Q_y = Mi^T J Mi
        self.Qy = [[sum(Mi[l][a] * J[l] * Mi[l][b] for l in range(4)) for b in range(4)] for a in range(4)]
        self.ch = myframe.Chamber(order, tuple(gaps))
        # the oriented forms in the Lorentz coordinates, for the key: o_k = eps_k F_{w(k)}
        self.o = {k: [(-1 if inside[k] else 1) * x for x in F[w[k]]] for k in range(6)}
    def Q(self, x, y): return sum(self.Qy[a][b] * x[a] * y[b] for a in range(4) for b in range(4))
    def future(self, x):
        """+1 if x (in y) is in the future nappe (taking the flip into account), -1 if in the past; x must be timelike"""
        p4 = sum(self.Mi[3][c] * x[c] for c in range(4)); s = 1 if p4 > 0 else -1
        return -s if self.flip else s

def drawing_key(fr):
    out = []
    for S in itertools.combinations(range(6), 4):
        d = myframe.det4([fr.o[x] for x in S]); out.append(myframe.sgn(d))
    return tuple(x * out[0] for x in out)
