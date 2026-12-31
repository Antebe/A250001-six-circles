"""drawing: a stored drawing (data/wit_6.txt) matched to the code of its arrangement, written for this review.
The crossing sequences come from ../../tools/geom.py (rigorous ball arithmetic, a helper that may be reused); the map is built
here from the sequences and matched to the map of the code (arr.py) by an isomorphism of maps (reflections allowed).
Result: for every code label k the circle as a vector c_k of R^{3,1} (exact rationals, <c, c> = 1, open planar disc = {<p, c> < 0}),
the sign sigma_k = +1 if the disc of the code (S = 1 side) is the planar disc, else -1, and the vertex correspondence."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, os, itertools
from fractions import Fraction
TOOLS = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, TOOLS)
sys.path.insert(0, SIX + '/check/second/tools')
import geom, arr
WIT = SIX + '/check/work/data/wit_6.txt'


def lorentz(x, y, r):
    """the circle |z - (x, y)| = r as a unit spacelike vector; <p(z), c> < 0 inside, p(z) = (x, y, (|z|^2 - 1)/2, (|z|^2 + 1)/2)"""
    lam = Fraction(1, 2) / r; n2 = x * x + y * y
    return (-2 * lam * x, -2 * lam * y, lam * (1 - n2 + r * r), -lam * (1 + n2 - r * r))


def ip(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] - a[3] * b[3]


def from_sequences(seq):
    """my map from cyclic sequences seq[i] = [(j, 'E'|'L')] (circle i counterclockwise enters / leaves the disc of j).
    vertex (min, max, which): which = 0 where the smaller circle enters the larger one; darts there in ccw order:
    [larger fwd, smaller fwd, larger bwd, smaller bwd] when the smaller one enters, [smaller fwd, larger fwd, ...] otherwise"""
    vid = {}
    def key(a, b, t):
        i, j = min(a, b), max(a, b); enter = (t == 'E')
        which = 0 if (a == i) == enter else 1          # which = 0: i enters j (then j leaves i)
        return (i, j, which)
    for a in range(len(seq)):
        for b, t in seq[a]: vid.setdefault(key(a, b, t), len(vid))
    V = len(vid); e = [-1] * (4 * V)
    def dart(a, b, t, fwd):
        i, j, which = key(a, b, t); v = vid[(i, j, which)]
        # a enters b at this vertex iff t == 'E'; the circle that enters has its forward dart counterclockwise after the forward dart of the other
        pos = 1 if t == 'E' else 0
        return 4 * v + pos + (0 if fwd else 2)
    for a in range(len(seq)):
        L = seq[a]
        for t in range(len(L)):
            x = dart(a, L[t][0], L[t][1], True); y = dart(a, L[(t + 1) % len(L)][0], L[(t + 1) % len(L)][1], False)
            assert e[x] < 0 and e[y] < 0; e[x] = y; e[y] = x
    assert all(x >= 0 for x in e)
    return e, vid


def iso(e1, e2):
    """an isomorphism of maps (darts 4v + k, k ccw): (phi, orientation +1/-1) with phi(e1[d]) = e2[phi(d)], or None"""
    V = len(e1) // 4
    if len(e2) != len(e1): return None
    for d0 in range(len(e2)):
        for o in (1, -1):
            phi = {0: d0}; todo = [0]; ok = True
            while todo and ok:
                d = todo.pop()
                for x, y in ((e1[d], e2[phi[d]]), ((d & ~3) | ((d + 1) & 3), (phi[d] & ~3) | ((phi[d] + o) & 3))):
                    if x in phi:
                        if phi[x] != y: ok = False; break
                    else: phi[x] = y; todo.append(x)
            if ok and len(phi) == len(e1) and len(set(phi.values())) == len(e1): return phi, o
    return None


class Drawing:
    def __init__(s, line, code):
        f = line.split(); s.index = int(f[0]); vals = f[1:]
        s.circ = [tuple(Fraction(float(v)) for v in vals[3 * i:3 * i + 3]) for i in range(len(vals) // 3)]
        ints = geom.ints_exact(vals); circ = [tuple(ints[3 * i:3 * i + 3]) for i in range(len(ints) // 3)]
        order, why = geom.seqs(circ)
        if order is None: raise ValueError('sequences: ' + str(why))
        e, vid = from_sequences(order)
        s.AR = arr.Arrangement(code); m = iso(e, s.AR.e)
        if m is None: raise ValueError('the drawing is not a drawing of this code')
        phi, o = m; s.orient = o
        # circle correspondence: drawing circle i -> code curve
        s.lab = {}
        for (i, j, which), v in vid.items():
            for k in range(4):
                d = 4 * v + k; circle = None
                # dart positions: 0/2 belong to the circle that does not enter, 1/3 to the one that enters (see from_sequences)
                enters = i if which == 0 else j; other = j if which == 0 else i
                circle = enters if k in (1, 3) else other
                c2 = s.AR.cid[phi[d]]
                if s.lab.setdefault(circle, c2) != c2: raise ValueError('inconsistent circle correspondence')
        assert sorted(s.lab.values()) == list(range(len(s.circ)))
        s.vmap = {key: phi[4 * v] >> 2 for key, v in vid.items()}           # drawing vertex -> code vertex
        inv = {c: i for i, c in s.lab.items()}
        s.c = {k: lorentz(*s.circ[inv[k]]) for k in range(len(s.circ))}       # code label -> Lorentz vector
        # sigma: is the code disc the planar disc?  test with the vertices: code side S vs geometric side
        s.sigma = {}
        for (i, j, which), v in vid.items():
            cv = s.vmap[(i, j, which)]
            for k in range(len(s.circ)):
                if k in s.AR.X[cv]: continue
                inside = s.geoside(i, j, which, inv[k])       # True if the vertex is inside the planar disc of drawing circle inv[k]
                sg = 1 if (s.AR.S[(cv, k)] == 1) == inside else -1
                if s.sigma.setdefault(k, sg) != sg: raise ValueError('inconsistent sides')
        s.inv = inv

    def geoside(s, i, j, which, k):
        """is the crossing (i, j, which) inside the planar disc of drawing circle k (exact sign via geom.sides)"""
        if not hasattr(s, '_sides'):
            ints = None
            s._sides = geom.sides([tuple(x) for x in s.circ_int()])
        pts = s._sides[(i, j)]
        # geom.sides: first = i enters j
        row = pts[0] if which == 0 else pts[1]
        return row[k] == -1

    def circ_int(s):
        vals = []
        for c in s.circ: vals += [str(float(x)) for x in c]
        ints = geom.ints_exact(vals); return [tuple(ints[3 * i:3 * i + 3]) for i in range(len(ints) // 3)]


def read_lines(n_lines, seed, skip=()):
    """n random lines of wit_6.txt"""
    import random
    rng = random.Random(seed); total = 596982; pick = set(rng.sample(range(total), n_lines))
    out = []
    with open(WIT) as f:
        for n, line in enumerate(f):
            if n in pick: out.append(line)
    return out


if __name__ == '__main__':
    lines = read_lines(int(sys.argv[1]), int(sys.argv[2])); ids = [int(l.split()[0]) for l in lines]
    codes = arr.read_codes(SIX + '/check/work/data/arr_6.txt', ids); bad = 0
    for l in lines:
        i = int(l.split()[0])
        try: D = Drawing(l, codes[i])
        except Exception as ex: bad += 1; print(i, 'FAIL', ex); continue
        # check <c, c> = 1 and that the crossing pairs agree
        assert all(ip(c, c) == 1 for c in D.c.values())
        for a, b in itertools.combinations(range(6), 2):
            g = ip(D.c[a], D.c[b]); cross = abs(g) < 1
            code_cross = any(set(D.AR.X[v]) == {a, b} for v in D.AR.X)
            assert cross == code_cross, (i, a, b)
    print(len(lines), 'drawings,', bad, 'failures')
