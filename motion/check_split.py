#!/usr/bin/env python3
"""Exact check that patterns of six circles have two drawings that no motion connects (section 17 of the paper, for a list of
patterns).  Integers only, standard library only.      python3 check_split.py split.json

For each pattern the file gives two drawings A, B (circles x, y, r), one or more sets q of four circles and, for each q, a proof
that the determinant det(q) of the rows (x, y, x^2+y^2-r^2, 1) cannot vanish for a drawing with the table of A.

 1. A and B are arrangements with the same map: the crossing points follow each other in the same order on each circle, and the
    outer faces correspond.  Both have the same table of sides.
 2. For each way to take the table of A to the table of B (renumbering, turning over, inside <-> outside) one of the determinants
    has the wrong sign in B.
 3. det(q) = 0 is impossible.  A drawing with det(q) = 0 and this table could be moved a little on the wall, so one may assume that
    no other determinant of four circles vanishes and that no three of the four forms are dependent.  Take the forms h of the
    circles (positive inside) up to positive factors.  With q = (a,b,c,d) and the other two circles e, f:
        h_d = s1 h_a + s2 h_b + s3 h_c,   h_f = m1 h_a + m2 h_b + m3 h_c + u h_e,    s1, s2, s3, u = +-1.
    The remaining six determinants det(x,y,e,f) are linear in m; they cut the space of m into 24 cones.  Inside a cone the order of
    the other four forms on each line h_i = h_j = 0 is constant.  The two crossing points P, P' of i and j are on this line, their
    places are known from the table (or there is no such place: the cone is impossible).  Let X_ijk be the common zero of h_i, h_j,
    h_k and Q the Lorentz form.  Then
        X_ijk between P and P' :  Q(X,X) < 0, and Q(X,Y) < 0 for two such points if both are taken on the side of P and P',
        X_ijk, X_ijl not between:  Q(X,X) > 0 and Q(X,Y) > 0 if both are taken on the way from P' to -P.
    If i and j do not cross, then Q(X_ijk,X_ijk) > 0.
    The file has positive polynomials in the cone coordinates t1, t2, t3 > 0 such that the sum of polynomial * (known sign) * Q(X,Y)
    is identically zero: contradiction.  A cone may first be cut into two (the sum of two generators is a new generator).
"""
import sys, json
from itertools import combinations, permutations, product
from functools import cmp_to_key
from math import isqrt, gcd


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
        m = D + r * r - R * R
        w = 4 * D * r * r - m * m                           # > 0: two crossing points, < 0: disjoint, 0: tangent
        assert w != 0
        if w < 0:
            continue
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
                pts.append((px, py, j, e))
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
        rot.append([(j, e) for _, _, j, e in pts])
    left = min(range(6), key=lambda i: C[i][0] - C[i][2])
    assert sum(C[i][0] - C[i][2] == C[left][0] - C[left][2] for i in range(6)) == 1
    return rot, left


def turned(l):
    k = l.index(min(l))
    return l[k:] + l[:k]


def same_map(A, B):
    """same order of the crossing points on each circle, same outer face"""
    (RA, la), (RB, lb) = rotation(A), rotation(B)
    # the outer face has the arc of the circle la with its leftmost point, between the last and the first point of the list
    return [turned(l) for l in RA] == [turned(l) for l in RB] and la == lb and (RA[la][-1], RA[la][0]) == (RB[lb][-1], RB[lb][0])


def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])


def det4(C, q):
    return det([[x, y, x * x + y * y - r * r, 1] for x, y, r in (C[i] for i in q)])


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


def ways(SA, SB):
    """all (pi, eps, mirror) that take the table SA to the table SB"""
    PA, PB = {k[:2] for k in SA}, {k[:2] for k in SB}
    return [(pi, eps, m) for pi in permutations(range(6)) if {tuple(sorted((pi[i], pi[j]))) for i, j in PA} == PB
            for m in (0, 1) for eps in product((1, -1), repeat=6) if moved(SA, pi, eps, m) == SB]


# ---- polynomials in t1, t2, t3: dictionaries exponent -> integer
def padd(f, g, s=1):
    h = dict(f)
    for k, v in g.items():
        h[k] = h.get(k, 0) + s * v
    return {k: v for k, v in h.items() if v}


def pmul(f, g):
    h = {}
    for a, x in f.items():
        for b, y in g.items():
            k = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
            h[k] = h.get(k, 0) + x * y
    return {k: v for k, v in h.items() if v}


def at1(f):
    """value at t = (1,1,1)"""
    return sum(f.values())


def pdet3(M):
    r = {}
    for p, s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
        r = padd(r, pmul(pmul(M[0][p[0]], M[1][p[1]]), M[2][p[2]]), s)
    return r


def zero(H, T):
    """X_T: common zero of the three forms T, divided by the common monomial and number"""
    X = [{k: -v if c % 2 else v for k, v in pdet3([[H[i][x] for x in range(4) if x != c] for i in T]).items()} for c in range(4)]
    ks = [k for f in X for k in f]
    m = [min(k[i] for k in ks) for i in range(3)]
    g = 0
    for f in X:
        for v in f.values():
            g = gcd(g, v)
    return [{(k[0] - m[0], k[1] - m[1], k[2] - m[2]): v // g for k, v in f.items()} for f in X]


TRI = list(combinations(range(6), 3))


def prim(v):
    g = 0
    for x in v:
        g = gcd(g, x)
    return tuple(x // g for x in v)


def cross3(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cones(s):
    """the 24 cones of the six planes spanned by two of the vectors e1, e2, e3, s (det(x,y,e,f) = 0), each by its three rays"""
    L = [(1, 0, 0), (0, 1, 0), (0, 0, 1), tuple(s)]
    pl = [cross3(a, b) for a, b in combinations(L, 2)]
    ray = sorted({prim(v) for a, b in combinations(pl, 2) for v in (cross3(a, b), cross3(b, a)) if any(v)})
    out = {}
    for T in combinations(ray, 3):
        if det([list(r) for r in T]) == 0:
            continue
        c = [sum(x) for x in zip(*T)]
        sg = tuple(sgn(dot(p, c)) for p in pl)
        if 0 not in sg and all(sg[n] * dot(p, r) >= 0 for n, p in enumerate(pl) for r in T):
            assert sg not in out
            out[sg] = T
    # number of parts of the space: 2 * (1 + sum over the lines in more than one plane of (number of planes - 1))
    lines = {max(r, tuple(-x for x in r)) for r in ray}
    assert len(out) == 2 * (1 + sum(sum(dot(p, l) == 0 for p in pl) - 1 for l in lines)) == 24
    return [out[k] for k in sorted(out)]


def forms(q, s, u, gen):
    """the six forms, coefficients = polynomials in the cone coordinates"""
    e, f = [x for x in range(6) if x not in q]
    one = {(0, 0, 0): 1}
    H = [None] * 6
    for n, i in enumerate(q[:3]):
        H[i] = [one if x == n else {} for x in range(4)]
    H[q[3]] = [{(0, 0, 0): x} for x in s] + [{}]
    H[e] = [{}, {}, {}, one]
    H[f] = [{k: g[x] for k, g in zip(((1, 0, 0), (0, 1, 0), (0, 0, 1)), gen) if g[x]} for x in range(3)] + [{(0, 0, 0): u}]
    return H


def known(H, side, pairs):
    """signs of Q(X_T, X_U) in the cone, {(T, U): sign}, T <= U; None if the table is impossible in this cone"""
    num = [[at1(f) for f in h] for h in H]                 # the forms at the point t = (1,1,1) of the cone
    X = {T: [at1(f) for f in zero(H, T)] for T in TRI}
    R, inner = {}, {}

    def put(T, U, v):
        return R.setdefault((min(T, U), max(T, U)), v) == v
    for i, j in pairs:
        ks = [k for k in range(6) if k not in (i, j)]
        Tk = {k: tuple(sorted((i, j, k))) for k in ks}
        # coordinates on the line h_i = h_j = 0: values of two of the other forms (independent there, that is {i,j,k0,k1} != q)
        k0, k1 = next(p for p in combinations(ks, 2) if det([num[x] for x in (i, j) + p]) != 0)
        crd = {k: (dot(num[k0], X[Tk[k]]), dot(num[k1], X[Tk[k]])) for k in ks}
        ray = [(k, g, (g * crd[k][0], g * crd[k][1]), [g * x for x in X[Tk[k]]]) for k in ks for g in (1, -1)]

        def cmp(a, b):
            a, b = a[2], b[2]
            ha, hb = (a[1], a[0]) < (0, 0), (b[1], b[0]) < (0, 0)
            if ha != hb:
                return 1 if ha else -1
            return -sgn(a[0] * b[1] - a[1] * b[0])         # 0 only for the two forms of q on a line of q: the same point
        ray.sort(key=cmp_to_key(cmp))
        place = []
        for e in (0, 1):
            for n in range(8):
                mid = [x + y for x, y in zip(ray[n][3], ray[(n + 1) % 8][3])]
                if all(sgn(dot(num[k], mid)) == side[i, j, e, k] for k in ks):
                    place.append(n)
                    break
            else:
                return None
        K = [k for k in ks if side[i, j, 0, k] != side[i, j, 1, k]]
        if len(K) == 4:                                    # P and P' in opposite places: the shorter way is not known
            if not all([put(Tk[k], Tk[k], -1) for k in ks]):
                return None
            continue
        a, b = place
        if (b - a) % 8 > 4:
            a, b = b, a
        between = [ray[(a + 1 + n) % 8] for n in range((b - a) % 8)]
        assert sorted(x[0] for x in between) == K          # the way from P to P' is shorter than a half turn
        rest = [ray[(b + 1 + n) % 8] for n in range(4 - len(K))]
        assert sorted(x[0] for x in between + rest) == ks
        for k, g, _, _ in between:
            if inner.setdefault(Tk[k], g) != g or not put(Tk[k], Tk[k], -1):
                return None
        for k, g, _, _ in rest:
            if not put(Tk[k], Tk[k], 1):
                return None
        for (k, g, _, _), (l, h, _, _) in combinations(rest, 2):
            if not put(Tk[k], Tk[l], g * h):
                return None
    for T in TRI:                                          # Q > 0 on the line of two circles that do not cross
        if any(p not in pairs for p in combinations(T, 2)) and not put(T, T, 1):
            return None
    for (T, g), (U, h) in combinations(sorted(inner.items()), 2):
        if not put(T, U, -g * h):
            return None
    return R


def control(C):
    """the rules of 'known' hold in the real drawing C (test of this program, not a part of the proof)"""
    side = table(C)
    H = [[{(0, 0, 0): v} if v else {} for v in (x, y, x * x + y * y - r * r, 1)] for x, y, r in C]
    # the point (px, py) of the plane is (2px, 2py, -1, -px^2-py^2): h_i = r^2 - |p - centre|^2, Q = v0^2 + v1^2 - 4 v2 v3
    X = {T: [at1(f) for f in zero(H, T)] for T in TRI}
    R = known(H, side, sorted({k[:2] for k in side}))
    for (T, U), g in R.items():
        a, b = X[T], X[U]
        assert sgn(a[0] * b[0] + a[1] * b[1] - 2 * a[2] * b[3] - 2 * a[3] * b[2]) == g
    return len(R)


def cases(q, side, pairs):
    """all relations s, signs u and cones, with the known signs"""
    for s in product((1, -1), repeat=3):
        for gen in cones(s):
            for u in (1, -1):
                yield s, u, gen, known(forms(q, s, u, gen), side, pairs)


def halves(gen, i, j):
    m = prim([x + y for x, y in zip(gen[i], gen[j])])
    a, b = list(gen), list(gen)
    a[i], b[j] = m, m
    return a, b


def check_leaf(H, R, terms):
    """terms = [T, U, [[a, b, c, coefficient], ...]] with positive coefficients"""
    total = {}
    X = {}
    for T, U, pol in terms:
        T, U = TRI[T], TRI[U]
        for V in (T, U):
            if V not in X:
                X[V] = zero(H, V)
        f = {(a, b, c): v for a, b, c, v in pol}
        assert f and len(f) == len(pol) and all(type(v) is int and v > 0 for v in f.values()) and min(min(k) for k in f) >= 0
        g = R[T, U]
        for x in range(4):
            for y in range(4):
                z = (min(x, y), max(x, y))
                total[z] = padd(total.get(z, {}), pmul(f, pmul(X[T][x], X[U][y])), g)
    assert terms and not any(total.values())


def check_wall(q, side, proof):
    """proof: list of nodes in the order in which they are used: [i, j] = cut the cone, {'terms': ...} = contradiction"""
    pairs = sorted({k[:2] for k in side})
    it = iter(proof)
    n = [0, 0, 0]

    def go(s, u, gen, R):
        x = next(it)
        if isinstance(x, list):
            n[2] += 1
            for g in halves(gen, *x):
                go(s, u, g, R)
        else:
            check_leaf(forms(q, s, u, gen), R, x['terms'])
            n[1] += 1
    for s, u, gen, R in cases(q, side, pairs):
        if R is None:
            n[0] += 1
        else:
            go(s, u, gen, R)
    assert next(it, None) is None
    return n


def check(D):
    A, B = ([tuple(c) for c in D[x]] for x in 'AB')
    assert same_map(A, B)
    SA, SB = table(A), table(B)
    assert SA == SB
    control(A), control(B)
    out = []
    for w in D['walls']:
        n = check_wall(tuple(w['q']), SA, w['proof'])
        out.append((tuple(w['q']), n))
    W = ways(SA, SB)
    wrong = []
    for pi, eps, m in W:
        bad = []
        for q, _ in out:
            f = eps[q[0]] * eps[q[1]] * eps[q[2]] * eps[q[3]] * (-1 if m else 1)
            if sgn(det4(A, q)) * f * sgn(det4(B, [pi[i] for i in q])) < 0:
                bad.append(q)
        assert bad
        wrong.append(bad)
    return len(SA) // 8, W, out, wrong


if __name__ == '__main__':
    data = json.load(open(sys.argv[1]))
    for D in data:
        P, W, out, wrong = check(D)
        print('pattern %d: %d crossing pairs, same map; %d way(s) to take A to B, in each a determinant changes its sign %s;' % (D['id'], P, len(W), wrong), flush=True)
        for q, n in out:
            print('    det%s cannot vanish: 384 cones, %d impossible, %d contradictions, %d cuts' % (q, *n), flush=True)
    print('ALL %d PATTERNS CHECKED' % len(data))
