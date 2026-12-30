"""keys.py -- my own enumeration of the keys that a labelled arrangement B can have (necessary conditions only).
A key is the chirotope (signs of the 15 minors, up to a common sign) of the six oriented forms h_c (h_c < 0 on the disc of c).
Conditions used (each is proved in REVIEW.md, section 'keys'):
 K1  the key is the chirotope of six forms in general position (all of them are obtained from the frame H_0..H_3 = coordinates,
     H_4 = (1,1,1,1), H_5 = (a,b,c,d) with an order of 0,a,b,c,d, and signs tau);
 K2  for each crossing pair i, j the sign vectors of its two crossings w.r.t. the other four forms are sign vectors of sectors of the
     2-plane L_ij = {h_i = h_j = 0} cut by the four forms;
 K3  the arc between the two crossings (length |K|, K = circles that separate them; two choices if |K| = 4) contains the future
     multiples of the triple points X_ijk, k in K;  every inside triple point gets the same sign from its three lines;
 K4  (optional) the orientation lemma of Section 10.2, calibrated on real drawings (orient.py).
"""
import itertools
from fractions import Fraction
import kf

SUB = kf.SUB


def det4(M):
    """exact determinant of a 4x4 integer matrix"""
    def d3(m):
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    return sum((-1) ** j * M[0][j] * d3([[r[k] for k in range(4) if k != j] for r in M[1:]]) for j in range(4))


def cof3(a, b, c):
    """the vector X with det[a, b, c, y] = <X, y> for all y (common point of three forms)"""
    out = []
    for j in range(4):
        m = [[r[k] for k in range(4) if k != j] for r in (a, b, c)]
        d = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
             + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
        out.append((-1) ** (j + 3) * d)
    return out


def dot(x, y): return sum(p * q for p, q in zip(x, y))


def realizations():
    """{key: six integer forms} for all chirotopes (one realization each)"""
    out = {}
    for order in itertools.permutations(range(5)):
        val = {sym: t for t, sym in enumerate(order)}            # increasing order of the symbols 0, a, b, c, d
        h5 = [val[s] - val[0] for s in range(1, 5)]
        base = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 1, 1, 1], h5]
        for tau in itertools.product((1, -1), repeat=6):
            H = [[t * v for v in r] for t, r in zip(tau, base)]
            m = [det4([H[c] for c in S]) for S in SUB]
            assert all(m)
            k = kf.norm([1 if x > 0 else -1 for x in m])
            out.setdefault(k, H)
    return out


def nullspace2(hi, hj):
    """an integer basis (u, w) of {x: hi.x = hj.x = 0}"""
    # the 2-plane is spanned by cofactor vectors cof3(hi, hj, e_k) for coordinate vectors e_k
    E = [[int(i == j) for j in range(4)] for i in range(4)]
    vs = [cof3(hi, hj, e) for e in E]
    vs = [v for v in vs if any(v)]
    u = vs[0]
    for w in vs[1:]:
        if any(u[p] * w[q] - u[q] * w[p] for p in range(4) for q in range(4)): return u, w
    raise ValueError


def line_data(H, i, j):
    """rays and sectors on L_ij.  Returns (others, rays, sectors): rays = cyclic list of (k, vector in R^4) of the 8 rays,
    sectors[t] = sign tuple (over others) of the sector between rays t and t+1"""
    u, w = nullspace2(H[i], H[j]); oth = [k for k in range(6) if k not in (i, j)]
    rays = []
    for k in oth:
        a, b = dot(H[k], u), dot(H[k], w)                        # phi_k(x u + y w) = a x + b y
        for s in (1, -1): rays.append((k, (-b * s, a * s)))      # kernel directions
    # sort by angle exactly: half-plane then cross product
    import functools
    def half(v): return 0 if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else 1
    def cmp(p, q):
        a, b = p[1], q[1]
        if half(a) != half(b): return half(a) - half(b)
        cr = a[0] * b[1] - a[1] * b[0]
        return -1 if cr > 0 else (1 if cr < 0 else 0)
    rays.sort(key=functools.cmp_to_key(cmp))
    vec = lambda p: [p[0] * u[t] + p[1] * w[t] for t in range(4)]
    sectors = []
    for t in range(8):
        p, q = rays[t][1], rays[(t + 1) % 8][1]
        mid = (p[0] + q[0], p[1] + q[1])                          # consecutive rays differ by less than pi
        x = vec(mid)
        sectors.append(tuple(1 if dot(H[k], x) > 0 else -1 for k in oth))
    return oth, [(k, vec(p)) for k, p in rays], sectors


class Real:
    def __init__(s, key, H):
        s.key, s.H = key, H; s.L = {}; s.X = {t: cof3(*[H[c] for c in t]) for t in kf.TRI}
    def line(s, i, j):
        if (i, j) not in s.L: s.L[i, j] = line_data(s.H, i, j)
        return s.L[i, j]


def vertex_signs(B):
    """{(i, j): [sign tuples of the two crossings over the other four circles, (i enters j) first]}  (sign -1: inside the disc)"""
    out = {}
    for i, j in kf.PAIRS:
        if not B.cross(i, j): continue
        oth = [k for k in range(6) if k not in (i, j)]; L = B.seq[i]; res = []
        for e in (1, 0):
            idx = L.index((j, e))
            res.append(tuple(-1 if B.side(i, idx, k) else 1 for k in oth))
        out[i, j] = res
    return out


def possible(B, R, VS=None, detail=False):
    """does the key of R pass K2 and K3 for the arrangement B?"""
    VS = VS or vertex_signs(B)
    choices = []                         # per crossing pair: list of {triple: sign}
    for (i, j), (s1, s2) in VS.items():
        oth, rays, sectors = R.line(i, j)
        if s1 not in sectors or s2 not in sectors: return (False, 'K2', (i, j)) if detail else False
        t1, t2 = sectors.index(s1), sectors.index(s2)
        K = {k for k, a, b in zip(oth, s1, s2) if a != b}
        arcs = []
        for direction in (1, -1):
            L = []; t = t1
            while t != t2:
                if direction == 1: L.append(rays[(t + 1) % 8]); t = (t + 1) % 8
                else: L.append(rays[t]); t = (t - 1) % 8
            if len(L) == len(K): arcs.append(L)
        if not arcs: return (False, 'arc', (i, j)) if detail else False
        if len(K) < 4: arcs = arcs[:1]
        opts = []
        for L in arcs:
            if sorted(k for k, _ in L) != sorted(K): continue
            d = {}
            for k, v in L:
                t = tuple(sorted((i, j, k))); X = R.X[t]
                # v is a positive multiple of +X or -X
                assert all(v[p] * X[q] == v[q] * X[p] for p in range(4) for q in range(4))
                p0 = next(p for p in range(4) if X[p] != 0)
                sg = 1 if v[p0] * X[p0] > 0 else -1
                d[t] = sg
            opts.append(d)
        if not opts: return (False, 'K', (i, j)) if detail else False
        choices.append(opts)
    # Krupp consistency: k in K_ij iff j in K_ik  (all three lines see the triple point inside)
    # and the signs agree; search over the bits
    def rec(n, acc):
        if n == len(choices): return True
        for d in choices[n]:
            if all(acc.get(t, s) == s for t, s in d.items()):
                new = dict(acc); new.update(d)
                if rec(n + 1, new): return True
        return False
    ins = {}
    for opts in choices:
        for t in opts[0]: ins.setdefault(t, 0); ins[t] += 1
    for t, c in ins.items():
        i, j, k = t
        if c != 3: return (False, 'krupp', t) if detail else False
    ok = rec(0, {})
    return ok if not detail else (ok, 'K3', None)


_REAL = None
def all_real():
    global _REAL
    if _REAL is None: _REAL = {k: Real(k, H) for k, H in realizations().items()}
    return _REAL


def keys_of(B, orient=None):
    """the set of keys that pass K2, K3 (and K4 if orient is given: a function (B, key) -> bool)"""
    VS = vertex_signs(B); out = set()
    for k, R in all_real().items():
        if possible(B, R, VS) and (orient is None or orient(B, k)): out.add(k)
    return out
