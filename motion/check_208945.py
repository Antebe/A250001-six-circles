#!/usr/bin/env python3
"""Exact check of the finite part of section 17 of the paper: arrangement 208945 of six circles has two drawings that no
motion connects.  The paper numbers the circles 1..6, this program 0..5.

Only integers are used (signs of u + v*sqrt(w) are decided by squaring, the order of the points on a circle with square
roots to 100 digits and an error bound).  No other file of the repository is read.

 1. A and B are arrangements (all pairs disjoint or crossing, no point on three circles) with the same map: the crossing
    points follow each other in the same order on each circle, and the outer faces correspond.
 2. For the numbering 0..5 both have the same table of sides.  Of all renumberings, turned over or not, on the sphere
    (the inside of a circle may become the outside), only this one takes the table of A to the table of B.
 3. det of the rows (x, y, x^2+y^2-r^2, 1) of the circles 0,1,2,3 is positive for A and negative for B.
 4. The two polynomial identities that show that this determinant cannot vanish for a drawing with this table.
"""
from itertools import combinations, permutations, product
from functools import cmp_to_key
from math import isqrt

A = [(1137, 2172, 828), (1578, 975, 634), (1054, 2236, 726), (1811, 882, 882), (777, 1812, 777), (1630, 1640, 106)]
B = [(2013, 987, 987), (874, 1497, 335), (1844, 1642, 316), (1299, 991, 991), (1035, 2264, 736), (1659, 1138, 607)]


def sgn(x):
    return (x > 0) - (x < 0)


def sgn_surd(u, v, w):
    """sign of u + v*sqrt(w), w > 0"""
    if sgn(u) * sgn(v) >= 0:
        return sgn(u) or sgn(v)
    return sgn(u) * sgn(u * u - v * v * w)


def table(C):
    """side[i, j, e, k], i < j crossing, k another circle: +1 if the crossing point e of i and j is inside of k, -1 outside.
    e = 0: the point on the left of the way from centre i to centre j, e = 1: on the right."""
    side = {}
    for i, j in combinations(range(6), 2):
        (x, y, r), (X, Y, R) = C[i], C[j]
        dx, dy = X - x, Y - y
        D = dx * dx + dy * dy
        w = 4 * D * r * r - (D + r * r - R * R) ** 2       # > 0: two crossing points, < 0: disjoint, 0: tangent
        assert w != 0
        if w < 0:
            continue
        m = D + r * r - R * R
        for e, s in ((0, 1), (1, -1)):
            # point = centre i + (m*(dx,dy) + s*sqrt(w)*(-dy,dx)) / (2D)
            for k in range(6):
                if k in (i, j):
                    continue
                a, b, c = C[k]
                px, py = x - a, y - b
                # |point - centre k|^2 - c^2 = px^2+py^2+r^2-c^2 + (m*(px dx+py dy) + s*sqrt(w)*(py dx - px dy))/D
                t = sgn_surd(D * (px * px + py * py + r * r - c * c) + m * (px * dx + py * dy), s * (py * dx - px * dy), w)
                assert t != 0
                side[i, j, e, k] = -t
    return side


def rotation(C):
    """for each circle the crossing points (other circle, e) counterclockwise, from the leftmost point of the circle on;
    also the circle with the leftmost point of the drawing"""
    N = 10 ** 100
    rot = []
    for i in range(6):
        pts = []
        for j in range(6):
            a, b = min(i, j), max(i, j)
            if i == j:
                continue
            (x, y, r), (X, Y, R) = C[a], C[b]
            dx, dy = X - x, Y - y
            D = dx * dx + dy * dy
            m = D + r * r - R * R
            w = 4 * D * r * r - m * m
            if w < 0:
                continue
            for e, s in ((0, 1), (1, -1)):
                z = isqrt(w * N * N)                       # sqrt(w)*N rounded down
                # point - centre i, times 2*D*N (each point has its own positive factor)
                px, py = 2 * D * N * (x - C[i][0]) + m * dx * N - s * z * dy, 2 * D * N * (y - C[i][1]) + m * dy * N + s * z * dx
                pts.append((px, py, D, j, e))
        err = 10 ** 60

        def cmp(P, T):
            """order by the angle, starting at the direction (-1, 0)"""
            hp, ht = P[1] > 0, T[1] > 0                    # lower half first
            assert min(abs(P[1]), abs(T[1])) > err
            if hp != ht:
                return 1 if hp else -1
            c = P[0] * T[1] - P[1] * T[0]
            assert abs(c) > err * (abs(P[0]) + abs(P[1]) + abs(T[0]) + abs(T[1]))
            return -1 if c > 0 else 1
        pts.sort(key=cmp_to_key(cmp))
        rot.append([(j, e) for *_, j, e in pts])
    left = min(range(6), key=lambda i: C[i][0] - C[i][2])
    assert sum(C[i][0] - C[i][2] == C[left][0] - C[left][2] for i in range(6)) == 1
    return rot, left


def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)))


def moved(S, pi, eps, mirror):
    """table after circle i gets the number pi[i], its inside is exchanged with its outside if eps[i] = -1, and a reflection"""
    T = {}
    for (i, j, e, k), v in S.items():
        a, b = pi[i], pi[j]
        f = e ^ (eps[i] * eps[j] == -1) ^ mirror
        if a > b:
            a, b, f = b, a, 1 - f
        T[a, b, f, pi[k]] = v * eps[k]
    return T


def turned(l):
    k = l.index(min(l))
    return l[k:] + l[:k]


(RA, la), (RB, lb) = rotation(A), rotation(B)
assert [turned(l) for l in RA] == [turned(l) for l in RB]
# the outer face has the arc of the circle la that contains its leftmost point, between the last and the first point of the list
assert la == lb and (RA[la][-1], RA[la][0]) == (RB[lb][-1], RB[lb][0])
V = sum(map(len, RA)) // 2
print('   vertices %d, edges %d, faces %d; outer face at circle %d' % (V, 2 * V, V + 2, la))
SA, SB = table(A), table(B)
assert SA == SB and len(SA) == 112
hits = [(pi, eps, m) for pi in permutations(range(6)) for m in (0, 1)
        if {tuple(sorted((pi[i], pi[j]))) for i, j, e, k in SA} == {(i, j) for i, j, e, k in SB}
        for eps in product((1, -1), repeat=6) if moved(SA, pi, eps, m) == SB]
print('1. both drawings are arrangements with 14 crossing pairs; the same order of the points, the same outer face, the same 112 sides')
print('2. ways to take A to B on the sphere:', hits)
assert hits == [(tuple(range(6)), (1,) * 6, 0)]
dA, dB = (det([[x, y, x * x + y * y - r * r, 1] for x, y, r in C[:4]]) for C in (A, B))
print('3. determinants', dA, dB)
assert dA > 0 > dB

# ---- 4. the wall is empty.  The part of the table that the proof uses:
used = {(0, 1): '++ 2 ++ 3 +- 4', (0, 2): '-- 1 -- 3 ++ 4 -- 5', (0, 3): '-- 1 ++ 2', (0, 4): '-+ 1 ++ 2 -+ 3 -- 5',
        (0, 5): '++ 1 ++ 2 ++ 3 ++ 4', (1, 3): '++ 0 ++ 2 -- 4 -- 5', (1, 5): '++ 4', (2, 3): '-- 0 -- 1 +- 4 -- 5',
        (2, 4): '-- 0 -- 1 -+ 3 -+ 5', (2, 5): '+- 4', (3, 5): '-- 0 -- 1 ++ 2 ++ 4'}
good = []
for eps in product((1, -1), repeat=6):   # the circles may be oriented by the inside (1) or by the outside (-1)
    for m in (0, 1):                      # and the drawing may be reflected
        S = moved(SA, range(6), eps, m)
        if all(S[i, j, e, int(k)] == (1 if s[e] == '+' else -1) for (i, j), t in used.items()
               for s, k in zip(t.split()[::2], t.split()[1::2]) for e in (0, 1)):
            good.append((eps, m))
print('4. the table of the proof belongs to the drawings with the orientations (1 inside, -1 outside; 1 = reflected):', good)
assert good

# polynomials in p, r, s, q_ij as dictionaries
# p, r, s are alpha, beta, gamma of the paper
names = ['p', 'r', 's'] + ['q%d%d' % (i, j) for i in range(4) for j in range(i, 4)]


class Pol(dict):
    def __add__(f, g):
        g = g if isinstance(g, Pol) else const(g)
        h = Pol(f)
        for m, c in g.items():
            h[m] = h.get(m, 0) + c
            if not h[m]:
                del h[m]
        return h
    __radd__ = __add__

    def __neg__(f):
        return Pol({m: -c for m, c in f.items()})

    def __sub__(f, g):
        return f + (-(g if isinstance(g, Pol) else const(g)))

    def __rsub__(f, g):
        return const(g) - f

    def __mul__(f, g):
        g = g if isinstance(g, Pol) else const(g)
        h = Pol()
        for m, c in f.items():
            for n, d in g.items():
                k = tuple(a + b for a, b in zip(m, n))
                h[k] = h.get(k, 0) + c * d
                if not h[k]:
                    del h[k]
        return h
    __rmul__ = __mul__


def const(c):
    return Pol({(0,) * len(names): c} if c else {})


def var(n):
    return Pol({tuple(int(m == n) for m in names): 1})


p, r, s = map(var, 'prs')
q = [[var('q%d%d' % (min(i, j), max(i, j))) for j in range(4)] for i in range(4)]
H = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (-1, 1, 1, 0), (0, 0, 0, 1), (-p, p + r, -s, 1)]     # H_0 .. H_5
X = {'024': (0, -1, 0, 0), '025': (0, -1, 0, p + r), '045': (0, s, p + r, 0), '015': (0, 0, 1, s), '123': (0, 0, 0, -1),
     '134': (1, 0, 1, 0), '035': (0, -1, 1, p + r + s), '235': (-1, -1, 0, r), '145': (s, 0, -p, 0), '245': (p + r, p, 0, 0),
     '345': (p + r + s, p + s, r, 0)}
for n, x in X.items():
    for i in n:
        assert not sum((const(1) * a * b for a, b in zip(H[int(i)], x)), const(0)), (n, i)


def Q(a, b):
    return sum((const(1) * X[a][i] * X[b][j] * q[i][j] for i in range(4) for j in range(4)), const(0))


# (coefficient, first point, second point, sign): sign * Q(first, second) > 0
first = [(p * r * r * (p + s) * (p + r + s), '015', '015', 1), (2 * p * r * r * (p + s), '045', '015', -1),
         (r * r * (p + r), '145', '145', 1), (p * s * s * (p + s) * (p + r + s), '235', '235', 1),
         (r * s * (p + s), '245', '245', -1), (p * s * (r - s), '345', '345', 1), (2 * p * r * s * s * (p + s), '035', '235', -1)]
n = p + r + s
second = [(p * r * s * (p + s) * (p + s) * n, '024', '024', 1), (2 * p * r * s * (p + s) * (p + s) * n, '024', '025', -1),
          (2 * p * r * (p + r) * (p + s) * (p + s), '045', '015', -1), (p * r * s * (p + r) * (p + r) * n, '134', '134', 1),
          (2 * p * r * s * (p + r) * (p + r) * (p + s) * n, '123', '134', -1), (r * (p + r) * (p + s) * (2 * p + 2 * r + s), '145', '145', 1),
          (2 * p * s * (p + r) * (p + r) * (p + s) * n, '235', '235', 1), (s * (p + s) * (p + s) * (2 * p + 2 * r + s), '245', '245', -1),
          (p * s * (p + r) * (s - r), '345', '345', 1), (2 * p * r * s * (p + r) * (p + r) * (p + s), '035', '235', -1)]
for name, L in (('r >= s', first), ('r <= s', second)):
    assert not sum((c * Q(a, b) * e for c, a, b, e in L), const(0))
    print('   identity for %s: %d terms, sum is 0; coefficients positive except the one of X345, which is a multiple of |r-s|' % (name, len(L)))
print('ALL CHECKS PASSED')
