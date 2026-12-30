#!/usr/bin/env python3
"""Independent check of the certificates "this pattern of six circles has two drawings that no motion connects".
Written from the mathematical argument only; nothing is imported from check_split.py or from the search agent's programs.

For a pattern: drawings A, B (integer circles), four circles q = (a,b,c,d), and leaves (polynomial identities).
Part A (elementary): A and B have the same labelled oriented pattern; the only way to carry the table of A to the table of B
        (renumbering, inside<->outside, mirror) is the identity; det(q) has opposite signs.
Part B (wall): no six circles with the table of A have det(q) = 0.
   After a small move on the wall: h_d = s1 h_a + s2 h_b + s3 h_c, h_f = m.(h_a,h_b,h_c) + u h_e, s_i, u = +-1, m inside one of 24 cones.
   For each of the 384 cases either some crossing point has no place (its sign vector is no sector of its plane), or the facts
   that are FORCED by the table contradict each other, or a leaf of the certificate is an identity
        sum (polynomial with positive coefficients) * sign * Q(X_T, X_U) == 0   with every term positive.
   Forced facts are found here by exhaustive random placement of the two crossing points in their sectors (exact rationals),
   not by rules: a sign is used only if it is the same in all placements.
"""
import sys, json, random
from fractions import Fraction as Fr
from functools import cmp_to_key
from itertools import combinations, permutations, product
from math import gcd
import mpmath as mp
import sympy as sp

mp.mp.dps = 200
TRI = list(combinations(range(6), 3))


def sgn(x):
    return (x > 0) - (x < 0)


# ---------------------------------------------------------------- Part A
def table_and_seqs(C):
    """S[i,j,e,k] = +1 if crossing point e of circles i<j lies inside circle k (e = 0: left of the way from centre i to centre j);
    seq[i] = crossing points (j, e) on circle i, counterclockwise, as a cyclic list"""
    S, pts = {}, {}
    for i, j in combinations(range(6), 2):
        (x, y, r), (X, Y, R) = C[i], C[j]
        dx, dy = X - x, Y - y
        D = dx * dx + dy * dy
        m = D + r * r - R * R
        w = 4 * D * r * r - m * m
        assert w != 0
        if w < 0:
            continue
        sq = mp.sqrt(w)
        for e, s in ((0, 1), (1, -1)):
            px = x + (m * dx - s * sq * dy) / (2 * D)
            py = y + (m * dy + s * sq * dx) / (2 * D)
            pts[i, j, e] = (px, py)
            for k in range(6):
                if k in (i, j):
                    continue
                a, b, c = C[k]
                v = c * c - ((px - a) ** 2 + (py - b) ** 2)
                assert abs(v) > mp.mpf(10) ** (-120), 'triple point?'
                S[i, j, e, k] = 1 if v > 0 else -1
    seq = []
    for i in range(6):
        L = []
        for (a, b, e), (px, py) in pts.items():
            if i in (a, b):
                L.append((mp.atan2(py - C[i][1], px - C[i][0]), b if a == i else a, e))
        L.sort()
        for n in range(len(L)):
            gap = (L[(n + 1) % len(L)][0] - L[n][0]) % (2 * mp.pi)
            assert gap > mp.mpf(10) ** (-100)
        seq.append([(j, e) for _, j, e in L])
    return S, seq


def cyc(l):
    k = l.index(min(l))
    return l[k:] + l[:k]


def moved(S, pi, eps, mirror):
    """the table after circle i is called pi[i], inside and outside of circle i are exchanged if eps[i] = -1, and a reflection.
    The point e = 0 of (i, j) is the one where circle i, run with its inside on the left, leaves the inside of j; hence the rule for e."""
    T = {}
    for (i, j, e, k), v in S.items():
        a, b = pi[i], pi[j]
        f = e ^ (eps[i] * eps[j] == -1) ^ mirror
        if a > b:
            a, b, f = b, a, 1 - f
        T[a, b, f, pi[k]] = v * eps[k]
    return T


def ways(SA, SB):
    PA, PB = {k[:2] for k in SA}, {k[:2] for k in SB}
    out = []
    for pi in permutations(range(6)):
        if {tuple(sorted((pi[i], pi[j]))) for i, j in PA} != PB:
            continue
        for mirror in (0, 1):
            for eps in product((1, -1), repeat=6):
                if moved(SA, pi, eps, mirror) == SB:
                    out.append((pi, eps, mirror))
    return out


def det_int(M):
    M = [[Fr(v) for v in r] for r in M]
    n, d = len(M), Fr(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None:
            return Fr(0)
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            if f:
                for c in range(i, n):
                    M[r][c] -= f * M[i][c]
    return d


def det4(C, q):
    return det_int([[x, y, x * x + y * y - r * r, 1] for x, y, r in (C[i] for i in q)])


# ---------------------------------------------------------------- cones
def cross3(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def prim(v):
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    return tuple(x // g for x in v)


def my_cones(s):
    """the 24 cones cut out by the six planes through two of e1, e2, e3, s; each by its three edge rays in lexicographic order"""
    L = [(1, 0, 0), (0, 1, 0), (0, 0, 1), tuple(s)]
    normals = [cross3(a, b) for a, b in combinations(L, 2)]
    cand = set()
    for n1, n2 in combinations(normals, 2):
        v = cross3(n1, n2)
        if any(v):
            cand.add(prim(v))
            cand.add(prim(tuple(-x for x in v)))
    chambers = {}
    for p in product(range(-5, 6), repeat=3):
        sg = tuple(sgn(dot(n, p)) for n in normals)
        if 0 not in sg:
            chambers.setdefault(sg, p)
    assert len(chambers) == 24
    out = []
    for sg in sorted(chambers):
        rays = sorted(r for r in cand if all(sg[k] * dot(n, r) >= 0 for k, n in enumerate(normals)))
        assert len(rays) == 3 and det_int([list(r) for r in rays]) != 0
        # the chamber is the open cone of the three rays
        c = [sum(x) for x in zip(*rays)]
        assert tuple(sgn(dot(n, c)) for n in normals) == sg
        out.append(tuple(rays))
    return out


# ---------------------------------------------------------------- one case, numbers
def forms_at(q, s, u, gens, t):
    e, f = [x for x in range(6) if x not in q]
    m = [sum(Fr(t[k]) * gens[k][x] for k in range(3)) for x in range(3)]
    H = [None] * 6
    for n in range(3):
        H[q[n]] = [Fr(int(x == n)) for x in range(4)]
    H[q[3]] = [Fr(s[0]), Fr(s[1]), Fr(s[2]), Fr(0)]
    H[e] = [Fr(0), Fr(0), Fr(0), Fr(1)]
    H[f] = m + [Fr(u)]
    return H


def zero_at(H, T):
    """common zero of the three forms: cofactors with alternating signs (same vector as in the certificate up to a positive factor)"""
    return [(-1) ** c * det_int([[H[i][x] for x in range(4) if x != c] for i in T]) for c in range(4)]


def plane_basis(r1, r2):
    for p, q in combinations(range(4), 2):
        dd = r1[p] * r2[q] - r1[q] * r2[p]
        if dd != 0:
            free = [c for c in range(4) if c not in (p, q)]
            basis = []
            for fc in free:
                b1, b2 = -r1[fc], -r2[fc]
                v = [Fr(0)] * 4
                v[fc] = Fr(1)
                v[p] = (b1 * r2[q] - r1[q] * b2) / dd
                v[q] = (r1[p] * b2 - b1 * r2[p]) / dd
                basis.append(v)
            return basis, free
    raise ValueError('forms of a pair are dependent')


def half(v):
    return 0 if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else 1


def cmp_dir(a, b):
    ha, hb = half(a), half(b)
    if ha != hb:
        return -1 if ha < hb else 1
    return -sgn(a[0] * b[1] - a[1] * b[0])


def cr(a, b):
    return a[0] * b[1] - a[1] * b[0]


def analyse(H, S, pairs, sample=True):
    """returns ('noplace', pair) or ('conflict', what) or ('facts', sign function data)"""
    X = {T: zero_at(H, T) for T in TRI}
    tsign = {}       # T -> set of forced signs of Q(X_T, X_T)
    orient = {}      # T -> set of forced orientations g (g X_T future timelike)
    psign = {}       # (T, U) -> set of forced signs of Q(X_T, X_U), T < U, from the plane of the common pair
    for T in TRI:
        if any(p not in pairs for p in combinations(T, 2)):
            tsign.setdefault(T, set()).add(1)
    for i, j in pairs:
        ks = [k for k in range(6) if k not in (i, j)]
        basis, free = plane_basis(H[i], H[j])
        lin = {k: (dot(H[k], basis[0]), dot(H[k], basis[1])) for k in ks}
        for k in ks:
            assert lin[k] != (0, 0)
        dirs = []
        for k in ks:
            d = (-lin[k][1], lin[k][0])
            dirs += [d, (-d[0], -d[1])]
        dirs.sort(key=cmp_to_key(cmp_dir))
        uniq = []
        for d in dirs:
            if uniq and cr(uniq[-1], d) == 0 and uniq[-1][0] * d[0] + uniq[-1][1] * d[1] > 0:
                continue
            uniq.append(d)
        if len(uniq) > 1 and cr(uniq[-1], uniq[0]) == 0 and uniq[-1][0] * uniq[0][0] + uniq[-1][1] * uniq[0][1] > 0:
            uniq.pop()
        n = len(uniq)
        assert n >= 6
        sect = {}
        for a in range(n):
            d1, d2 = uniq[a], uniq[(a + 1) % n]
            assert cr(d1, d2) > 0
            mid = (d1[0] + d2[0], d1[1] + d2[1])
            sv = tuple(sgn(lin[k][0] * mid[0] + lin[k][1] * mid[1]) for k in ks)
            assert 0 not in sv and sv not in sect
            sect[sv] = (d1, d2)
        want = [tuple(S[i, j, e, k] for k in ks) for e in (0, 1)]
        if want[0] not in sect or want[1] not in sect:
            return ('noplace', (i, j))
        if not sample:
            continue
        xy = {k: (X[tuple(sorted((i, j, k)))][free[0]], X[tuple(sorted((i, j, k)))][free[1]]) for k in ks}
        for k in ks:                                         # X_ijk lies in the plane, on the zero line of h_k
            v = X[tuple(sorted((i, j, k)))]
            assert dot(H[i], v) == 0 and dot(H[j], v) == 0 and lin[k][0] * xy[k][0] + lin[k][1] * xy[k][1] == 0 and any(xy[k])
        # The two crossing points: P = d1 + lam d2 in its sector, P' = e1 + mu e2 in its sector, lam, mu > 0 (up to positive factors).
        # A function that is linear in P (or in P', or bilinear in both) has a constant sign for all lam, mu > 0
        # if and only if its values at the corners are all >= 0 or all <= 0 and not all zero.  So "forced" is decided exactly.
        (d1, d2), (e1, e2) = sect[want[0]], sect[want[1]]

        def forced(vals):
            if all(v >= 0 for v in vals) and any(v > 0 for v in vals):
                return 1
            if all(v <= 0 for v in vals) and any(v < 0 for v in vals):
                return -1
            return None
        sdd = forced([cr(a, b) for a in (d1, d2) for b in (e1, e2)])            # sign of cr(P, P')
        sa = {k: forced([cr(xy[k], b) for b in (e1, e2)]) for k in ks}          # alpha = cr(X, P') / cr(P, P')
        sb = {k: forced([cr(a, xy[k]) for a in (d1, d2)]) for k in ks}          # beta  = cr(P, X) / cr(P, P')
        for k in ks:
            T = tuple(sorted((i, j, k)))
            if sa[k] is not None and sb[k] is not None:
                tsign.setdefault(T, set()).add(-sa[k] * sb[k])                  # Q(X,X) = 2 alpha beta Q(P,P'), Q(P,P') < 0
                if sa[k] == sb[k] and sdd is not None:
                    orient.setdefault(T, set()).add(sa[k] * sdd)                # alpha, beta > 0: X future; < 0: -X future
        for k, l2 in combinations(ks, 2):
            # Q(X_k, X_l) = (alpha_k beta_l + beta_k alpha_l) Q(P,P'); numerator bilinear in (P, P')
            # used only if no cancellation is needed: all eight products have the same sign.  Then the sign depends only on the
            # order of the rays, which is the same at every point of the cone (tested below at two points of each cone).
            v = forced([p for a in (d1, d2) for b in (e1, e2) for p in (cr(xy[k], b) * cr(a, xy[l2]), cr(a, xy[k]) * cr(xy[l2], b))])
            if v is not None:
                T, U = sorted((tuple(sorted((i, j, k))), tuple(sorted((i, j, l2)))))
                psign.setdefault((T, U), set()).add(-v)
    if not sample:
        return ('facts', None)
    for T, v in tsign.items():
        if len(v) > 1:
            return ('conflict', ('type', T))
    for T, v in orient.items():
        if len(v) > 1:
            return ('conflict', ('future and past', T))
    for T, U in combinations(TRI, 2):
        v = set(psign.get((T, U), set()))
        if T in orient and U in orient:
            v.add(-next(iter(orient[T])) * next(iter(orient[U])))
        if len(v) > 1:
            return ('conflict', ('pair', T, U))
        if v:
            psign[T, U] = v
    return ('facts', (tsign, orient, psign))


def sign_of(facts, T, U):
    tsign, orient, psign = facts
    if T == U:
        v = tsign.get(T, set())
    else:
        T, U = sorted((T, U))
        v = psign.get((T, U), set())
    return next(iter(v)) if len(v) == 1 else None


# ---------------------------------------------------------------- one leaf, symbols
t1, t2, t3 = TS = sp.symbols('t1 t2 t3')
QS = sp.Matrix(4, 4, lambda x, y: sp.Symbol('Q%d%d' % (min(x, y), max(x, y))))


def forms_sym(q, s, u, gens):
    e, f = [x for x in range(6) if x not in q]
    H = [None] * 6
    for n in range(3):
        H[q[n]] = [sp.Integer(int(x == n)) for x in range(4)]
    H[q[3]] = [sp.Integer(v) for v in s] + [sp.Integer(0)]
    H[e] = [sp.Integer(0)] * 3 + [sp.Integer(1)]
    H[f] = [sum(TS[k] * gens[k][x] for k in range(3)) for x in range(3)] + [sp.Integer(u)]
    return H


def zero_sym(H, T):
    """the vector X_T of the certificate: cofactors, divided by their common monomial and common integer factor"""
    cof = [sp.expand((-1) ** c * sp.Matrix([[H[i][x] for x in range(4) if x != c] for i in T]).det()) for c in range(4)]
    polys = [sp.Poly(v, *TS) for v in cof if v != 0]
    mon = [min(m[i] for p in polys for m in p.monoms()) for i in range(3)]
    g = 0
    for p in polys:
        for cf in p.coeffs():
            g = gcd(g, abs(int(cf)))
    den = g * t1 ** mon[0] * t2 ** mon[1] * t3 ** mon[2]
    return [sp.expand(sp.cancel(v / den)) for v in cof]


def leaf_closes(q, s, u, gens, facts, terms):
    H = forms_sym(q, s, u, gens)
    Xs = {}
    total = sp.Integer(0)
    if not terms:
        return False, 'empty'
    for Ti, Ui, pol in terms:
        T, U = TRI[Ti], TRI[Ui]
        g = sign_of(facts, T, U)
        if g is None:
            return False, 'sign of Q(X%s, X%s) is not forced' % (T, U)
        f = sp.Integer(0)
        seen = set()
        for a, b, c, v in pol:
            if not all(type(z) is int for z in (a, b, c, v)) or min(a, b, c) < 0 or v <= 0 or (a, b, c) in seen:
                return False, 'bad coefficient'
            seen.add((a, b, c))
            f += v * t1 ** a * t2 ** b * t3 ** c
        for V in (T, U):
            if V not in Xs:
                Xs[V] = sp.Matrix(zero_sym(H, V))
        total += f * g * (Xs[T].T * QS * Xs[U])[0, 0]
    return sp.expand(total) == 0, 'identity'


# ---------------------------------------------------------------- driver
def check_pattern(D, verbose=True):
    A, B = [tuple(c) for c in D['A']], [tuple(c) for c in D['B']]
    SA, seqA = table_and_seqs(A)
    SB, seqB = table_and_seqs(B)
    same_seq = [cyc(l) for l in seqA] == [cyc(l) for l in seqB]
    W = ways(SA, SB)
    ident = (tuple(range(6)), (1,) * 6, 0)
    pairs = sorted({k[:2] for k in SA})
    res = {'id': D['id'], 'pairs': len(pairs), 'same sequences': same_seq, 'same table': SA == SB, 'ways': len(W), 'only identity': W == [ident], 'walls': []}
    for w in D['walls']:
        q = tuple(w['q'])
        dA, dB = det4(A, q), det4(B, q)
        leaves = [x['terms'] for x in w['proof'] if isinstance(x, dict)]
        assert len(leaves) == len(w['proof']), 'cuts are not implemented here'
        cnt = {'noplace': 0, 'conflict': 0, 'leaf': 0, 'open': 0}
        used = set()
        notes = []
        for s in product((1, -1), repeat=3):
            for gens in my_cones(s):
                for u in (1, -1):
                    # places at three different points of the cone
                    r = [analyse(forms_at(q, s, u, gens, t), SA, pairs, sample=False)[0]
                         for t in ((1, 1, 1), (Fr(1, 7), 3, Fr(11, 5)), (9, Fr(2, 3), Fr(1, 13)))]
                    assert len(set(r)) == 1, 'places depend on the point of the cone'
                    if r[0] == 'noplace':
                        cnt['noplace'] += 1
                        continue
                    kind, facts = analyse(forms_at(q, s, u, gens, (Fr(3, 2), Fr(5, 7), Fr(11, 4))), SA, pairs)
                    kind2, facts2 = analyse(forms_at(q, s, u, gens, (Fr(1, 9), 6, Fr(4, 3))), SA, pairs)
                    assert kind == kind2 and (kind != 'facts' or facts == facts2), 'facts depend on the point of the cone'
                    if kind == 'conflict':
                        cnt['conflict'] += 1
                        notes.append((s, u, gens, facts))
                        continue
                    hit = None
                    why = []
                    for n, terms in enumerate(leaves):
                        ok, msg = leaf_closes(q, s, u, gens, facts, terms)
                        if ok:
                            hit = n
                            break
                        why.append(msg)
                    if hit is None:
                        cnt['open'] += 1
                        notes.append((s, u, gens, 'OPEN', why))
                    else:
                        cnt['leaf'] += 1
                        used.add(hit)
                        notes.append((s, u, gens, 'closed by leaf %d' % hit))
        res['walls'].append({'q': q, 'detA': int(dA), 'detB': int(dB), 'opposite': sgn(dA) * sgn(dB) < 0, 'cases': cnt,
                             'leaves used': sorted(used), 'leaves': len(leaves), 'notes': notes})
    return res


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        data = json.load(open(fn))
        if isinstance(data, dict):
            data = [data]
        for D in data:
            r = check_pattern(D)
            print('pattern', r['id'], '| crossing pairs', r['pairs'], '| same cyclic sequences', r['same sequences'], '| same table', r['same table'],
                  '| ways from A to B:', r['ways'], '(only the identity)' if r['only identity'] else '(NOT only the identity)', flush=True)
            for w in r['walls']:
                print('   q =', w['q'], ' det A =', w['detA'], ' det B =', w['detB'], ' opposite signs:', w['opposite'])
                print('   384 cases:', w['cases'], '| leaves used', w['leaves used'], 'of', w['leaves'])
                for nt in w['notes']:
                    print('      ', nt)
            ok = r['same sequences'] and r['same table'] and r['only identity'] and all(
                w['opposite'] and w['cases']['open'] == 0 and sum(w['cases'].values()) == 384 and len(w['leaves used']) == w['leaves'] for w in r['walls'])
            print('   VERDICT:', 'PROVED (by this check)' if ok else 'NOT PROVED', flush=True)
