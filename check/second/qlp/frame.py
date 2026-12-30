"""frame.py -- my own implementation of the projective frame of Section 10 (paper/s6.tex), written from the paper for this review.

Frame.  Planes 0..3 are the coordinate functions, plane 4 is (1,1,1,1), plane 5 is (a,b,c,d).  A chamber is the order of the five
numbers 0,a,b,c,d; it is given as a tuple `order` of the symbols (0 = "0", 1..4 = a..d) in increasing order of their values
(the convention of the repository, so that chambers can be compared).  The gaps g_0..g_3 > 0 are the differences of consecutive values.

Triple points.  X[abc] (a<b<c) is the vector with  h . X[abc] = det[h, H_a, H_b, H_c]  for every linear form h.

Chamber constancy (proved in REVIEW.md, section 3.4): every 4x4 minor of the six forms is +-1 or +-(a sum of consecutive gaps); the
cyclic order of the rays on a line L_ij, read in the coordinates (H_k1, H_k2) of L_ij, is decided by signs of such minors and of
products of two of them; the sign vectors of the sectors as well.  So every combinatorial datum used below is constant on the open
chamber, and one exact evaluation at an integer point of the chamber decides it.  (Checked again at random points by `constancy`.)

Case.  (order, tau, bits): tau_0 = +1; bits: for every crossing pair whose two vertices are separated by all four other circles, which
of the two opposite arcs holds the future part of the interior; bit 0 = the arc that contains the ray +X[sorted(i,j,k0)], k0 the
smallest other plane.  (The repository uses another convention for the bits; cases are matched by their constraints.)
"""
import itertools
from fractions import Fraction
from functools import cmp_to_key

ORDERS = list(itertools.permutations(range(5)))
TAUS = [(1,) + t for t in itertools.product((1, -1), repeat=5)]
TRIS = list(itertools.combinations(range(6), 3))
PAIRS = list(itertools.combinations(range(6), 2))
SUB4 = list(itertools.combinations(range(6), 4))
W = (Fraction(1, 4), Fraction(1), Fraction(4))          # weights of the sample points on lines of non-crossing pairs


def sgn(x): return (x > 0) - (x < 0)


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def det4(m):
    return sum((-1) ** c * m[0][c] * det3([[r[k] for k in range(4) if k != c] for r in m[1:]]) for c in range(4) if m[0][c])


def dot(a, b): return sum(x * y for x, y in zip(a, b))


def planes(order, g):
    pos = {s: t for t, s in enumerate(order)}
    x = [0]
    for t in range(4): x.append(x[-1] + g[t])
    val = [x[pos[s]] - x[pos[0]] for s in range(5)]
    return [[int(r == c) for c in range(4)] for r in range(4)] + [[1, 1, 1, 1], val[1:]]


def cof(Ha, Hb, Hc):
    M = (Ha, Hb, Hc)
    return [(-1) ** l * det3([[r[c] for c in range(4) if c != l] for r in M]) for l in range(4)]


def tri(*a): return tuple(sorted(a))


def _cmp_angle(a, b):
    ha = 0 if (a[1] > 0 or (a[1] == 0 and a[0] > 0)) else 1
    hb = 0 if (b[1] > 0 or (b[1] == 0 and b[0] > 0)) else 1
    if ha != hb: return ha - hb
    cr = a[0] * b[1] - a[1] * b[0]
    return -1 if cr > 0 else (1 if cr < 0 else 0)


class Geo:
    """exact data of one chamber at one integer point g"""
    def __init__(self, order, g=(1, 2, 3, 5)):
        self.order = order; self.g = g
        H = self.H = planes(order, g)
        self.X = {t: cof(H[t[0]], H[t[1]], H[t[2]]) for t in TRIS}
        self.minor = {S: det4([H[x] for x in S]) for S in SUB4}
        assert all(self.minor.values()), 'a minor vanishes: g not in the open chamber'
        self.line = {}
        for i, j in PAIRS:
            oth = [k for k in range(6) if k not in (i, j)]; k1, k2 = oth[0], oth[1]
            Xk = {k: self.X[tri(i, j, k)] for k in oth}
            w = {k: (dot(H[k1], Xk[k]), dot(H[k2], Xk[k])) for k in oth}
            rays = [(k, s) for k in oth for s in (1, -1)]
            rays.sort(key=cmp_to_key(lambda a, b: _cmp_angle((a[1] * w[a[0]][0], a[1] * w[a[0]][1]), (b[1] * w[b[0]][0], b[1] * w[b[0]][1]))))
            for t in range(8):                                     # strict cyclic order: no two rays on one ray
                a, b = rays[t], rays[(t + 1) % 8]
                va = (a[1] * w[a[0]][0], a[1] * w[a[0]][1]); vb = (b[1] * w[b[0]][0], b[1] * w[b[0]][1])
                assert va[0] * vb[1] - va[1] * vb[0] > 0, 'rays not in strict convex position'
            sec = []
            for t in range(8):
                (ka, sa), (kb, sb) = rays[t], rays[(t + 1) % 8]
                u = [sa * x + sb * y for x, y in zip(Xk[ka], Xk[kb])]
                sv = tuple(sgn(dot(H[m], u)) for m in oth); assert 0 not in sv
                sec.append(sv)
            assert len(set(sec)) == 8
            self.line[(i, j)] = (oth, rays, sec, {sv: t for t, sv in enumerate(sec)})


_GEO = {}
def geo(order, g=(1, 2, 3, 5)):
    if (order, g) not in _GEO: _GEO[(order, g)] = Geo(order, g)
    return _GEO[(order, g)]


def signature(G):
    """the combinatorial data of a chamber point (for the constancy test)"""
    return (tuple(sgn(G.minor[S]) for S in SUB4), tuple((ij, tuple(G.line[ij][1]), tuple(G.line[ij][2])) for ij in PAIRS),
            tuple((t, tuple(sgn(G.X[t][l]) for l in range(4))) for t in TRIS))


def constancy(order, npts, rng):
    """the combinatorial data agree at npts random integer points of the chamber (cyclic rotation of the ray lists allowed)"""
    def norm(G):
        out = []
        for ij in PAIRS:
            oth, rays, sec, _ = G.line[ij]
            t0 = rays.index((oth[0], 1)); out.append((tuple(rays[t0:] + rays[:t0]), tuple(sec[t0:] + sec[:t0])))
        return tuple(sgn(G.minor[S]) for S in SUB4), tuple(out)
    ref = norm(geo(order))
    for _ in range(npts):
        g = tuple(int(x) for x in rng.integers(1, 10 ** 6, size=4))
        if norm(Geo(order, g)) != ref: return False
    return True


# ---------------- orientation rules (Lemma 10.2 / ORIENTATION_RULES.md), from the map alone ----------------

def orientation_triples(seq, side):
    """seq: {c: [(vertex, other circle), ..]} along c with its disc on the left (map orientation); side(v, x) = +1 if vertex v lies in the
    disc of x, -1 if not.  Returns (R1, R2): lists of (c, x, y, z, a), a = a_x a_y a_z, where the pattern of the six ends read along c is
    x x y y z z (R1) or x x y z y z (R2), and a_t is the side w.r.t. t of an end of a chord that does not cross t."""
    R1, R2 = [], []
    for c, L in seq.items():
        lab = [o for v, o in L]
        vert = {}
        for v, o in L: vert.setdefault(o, v)
        for xyz in itertools.combinations(sorted(set(lab)), 3):
            s = [o for o in lab if o in xyz]; assert len(s) == 6
            adj = [s[q] == s[q - 1] for q in range(6)]
            if sum(adj) == 3:                                            # three caps
                x, y, z = [s[q] for q in range(6) if not adj[q]]
                kind = 1
            elif sum(adj) == 1:                                          # a cap x and two crossing chords y, z
                q = adj.index(True); x = s[q]; y, z = s[(q + 1) % 6], s[(q + 2) % 6]
                assert len({x, y, z}) == 3 and s[(q + 3) % 6] == y and s[(q + 4) % 6] == z and s[(q + 5) % 6] == x
                kind = 2
            else:
                continue
            use = {x: y, y: x, z: x}                                     # a chord that does not cross t, for t = x, y, z
            a = 1
            for t in (x, y, z): a *= side(vert[use[t]], t)
            (R1 if kind == 1 else R2).append((c, x, y, z, a))
    return R1, R2


def triples_for(A, p):
    """orientation triples of arrangement A (arr.Arr) in the plane labels of the gauge p (circle c -> plane p[c])"""
    inv = {p[c]: c for c in range(6)}
    seq = {p[k]: [(v, p[o]) for v, o in L] for k, L in A.seq.items()}
    return orientation_triples(seq, lambda v, x: A.vside[v][inv[x]])


def orient_ok(G, tau, trip):
    vals = set()
    for c, x, y, z, a in trip:
        d = det4([G.H[c], G.H[x], G.H[y], G.H[z]]); assert d
        vals.add(a * tau[c] * tau[x] * tau[y] * tau[z] * sgn(d))
        if len(vals) > 1: return False
    return True


# ---------------- cases ----------------

def cases(A, p=None, chi=0, g=(1, 2, 3, 5)):
    """all cases of arrangement A (arr.Arr) in gauge p (circle c -> plane p[c]); chi 0: no orientation rule, 1: rule R1, 2: R1 and R2.
    yields dicts with the constraints of each case:
      inside  {tri: s}  the triple point s*X[tri] is future with Q < 0,
      outside {tri}     Q(X[tri]) > 0,
      lens    {(i,j): (P, R)}  P = (tri, s), R = (tri, s): the boundary rays of the common sector of the two vertices (K empty),
      noncross [(i,j)]  Q > 0 on the whole line."""
    if p is None: p = list(range(6))
    pairs, seq = A.relabel(p)
    R1, R2 = triples_for(A, p)
    trip = [] if chi == 0 else (R1 if chi == 1 else R1 + R2)
    cross = sorted(pairs); non = [ij for ij in PAIRS if ij not in pairs]
    K = {ij: [k for k in vs[0] if vs[0][k] != vs[1][k]] for ij, vs in pairs.items()}
    four = [ij for ij in cross if len(K[ij]) == 4]
    for order in ORDERS:
        G = geo(order, g)
        for tau in TAUS:
            base_in = {}; outside = set(); lens = {}; ok = True; arcs4 = {}
            for ij in cross:
                oth, rays, sec, idx = G.line[ij]; vs = pairs[ij]
                t0 = idx.get(tuple(tau[k] * vs[0][k] for k in oth)); t1 = idx.get(tuple(tau[k] * vs[1][k] for k in oth))
                if t0 is None or t1 is None: ok = False; break
                Kij = K[ij]
                if t0 == t1:
                    assert not Kij
                    (ka, sa), (kb, sb) = rays[t0], rays[(t0 + 1) % 8]
                    lens[ij] = ((tri(*ij, ka), sa), (tri(*ij, kb), sb))
                    for k in oth: outside.add(tri(*ij, k))
                    continue
                fwd = [rays[(t0 + 1 + s) % 8] for s in range((t1 - t0) % 8)]
                bwd = [rays[(t1 + 1 + s) % 8] for s in range((t0 - t1) % 8)]
                for k in oth:
                    if k not in Kij: outside.add(tri(*ij, k))
                if len(Kij) < 4:
                    arc = fwd if len(fwd) == len(Kij) else bwd
                    assert len(arc) == len(Kij) and sorted(k for k, s in arc) == sorted(Kij)
                    for k, s in arc:
                        t = tri(*ij, k)
                        if base_in.get(t, s) != s: ok = False; break
                        base_in[t] = s
                    if not ok: break
                else:
                    assert len(fwd) == 4 and len(bwd) == 4
                    a0 = fwd if (oth[0], 1) in fwd else bwd; a1 = bwd if a0 is fwd else fwd
                    arcs4[ij] = (a0, a1)
            if not ok: continue
            if trip and not orient_ok(G, tau, trip): continue
            for bits in itertools.product((0, 1), repeat=len(four)):
                ins = dict(base_in); good = True
                for ij, b in zip(four, bits):
                    for k, s in arcs4[ij][b]:
                        t = tri(*ij, k)
                        if ins.get(t, s) != s: good = False; break
                        ins[t] = s
                    if not good: break
                if not good: continue
                yield {'order': order, 'tau': tau, 'bits': bits, 'four': four, 'inside': ins, 'outside': set(outside), 'lens': dict(lens),
                       'noncross': non, 'K': K}


def key(order, tau, p, g=(1, 2, 3, 5)):
    """signs of the 15 minors of the oriented planes tau H, rows in the order of the original circle labels, normalised so that the first is +1"""
    G = geo(order, g); out = []
    for S in SUB4:
        d = det4([G.H[p[x]] for x in S]); s = sgn(d)
        for x in S: s *= tau[p[x]]
        out.append(s)
    return tuple(x * out[0] for x in out)


# ---------------- rows of a case (canonical form, for comparison and for checking) ----------------
# a vector is a tuple of terms (coef, tri, s): coef 'lam' (the parameter of the lens of the pair common to the two triples) or a Fraction;
# the vector is  sum coef * s * X[tri].

def rows_of(case):
    """all rows  s Q(u, w) > 0  that Lemma 10.1 gives for the case (my derivation), as a list of (s, u, w)"""
    rows = []; fut = []
    for t, s in sorted(case['inside'].items()):
        u = ((Fraction(1), t, s),); rows.append((-1, u, u)); fut.append(u)
    for t in sorted(case['outside']):
        u = ((Fraction(1), t, 1),); rows.append((1, u, u))
    for ij, (P, R) in sorted(case['lens'].items()):
        up = ((Fraction(1),) + P,); ur = ((Fraction(1),) + R,); rows.append((-1, up, ur))
        y = ((Fraction(1),) + P, ('lam',) + R); rows.append((-1, y, y)); fut.append(y)
    for ij in case['noncross']:
        G = geo(case['order']); oth, rays, sec, _ = G.line[ij]
        for k in oth:
            u = ((Fraction(1), tri(*ij, k), 1),); rows.append((1, u, u))
        for t in range(4):
            (ka, sa), (kb, sb) = rays[t], rays[t + 1]
            for w in W:
                u = ((Fraction(1), tri(*ij, ka), sa), (w, tri(*ij, kb), sb)); rows.append((1, u, u))
    for a in range(len(fut)):
        for b in range(a + 1, len(fut)): rows.append((-1, fut[a], fut[b]))
    return rows


def canon_vec(u):
    """canonical form of a vector for comparing constraints: without parameter, up to a positive factor (first coefficient +-1);
    a lens vector P + lam R is recorded as the unordered pair {P, R} with signs (P + lam R for some lam > 0 <=> R + mu P for some mu > 0)"""
    if any(t[0] == 'lam' for t in u):
        return ('L',) + tuple(sorted((t[1], int(t[2]) if t[0] == 'lam' else frame_sign(Fraction(t[0]) * t[2])) for t in u))
    terms = sorted(u, key=lambda t: t[1])
    c0 = abs(Fraction(terms[0][0]) * terms[0][2])
    return ('c',) + tuple((t[1], Fraction(t[0]) * t[2] / c0) for t in terms)


def frame_sign(x):
    assert abs(x) == 1, 'lens vector with a weight'
    return int(x)


def neg(cv): return (cv[0],) + tuple((t, -c) for t, c in cv[1:])


def canon_row(s, u, w):
    a, b = canon_vec(u), canon_vec(w)
    if u == w or a == b:                                   # Q(u,u): invariant under u -> -u
        return ('Q', s, min(a, neg(a)))
    o1 = tuple(sorted((a, b))); o2 = tuple(sorted((neg(a), neg(b))))
    return ('B', s, min(o1, o2))
