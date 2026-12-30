#!/usr/bin/env python3
"""Exact check of the finite part of section 17.3 of the paper: three arrangements of six circles with a symmetry that no motion realizes.
Integers only, standard library only.      python3 check_symmetries.py [arr_6.txt]

For each arrangement the file symmetric.json has one drawing (circles x, y, r).  The program
 1. reads the code of the arrangement (line number = index, from 0) from arr_6.txt, if this file is named, and checks that the drawing has this map;
 2. finds all ways to renumber the circles, to exchange inside and outside and to reflect that take the drawing's map to itself (cyclic orders and sides);
    there is exactly one besides the identity, the automorphism g; it prints how g acts on the faces;
 3. checks the facts that the proofs of the two propositions use;
 4. checks that g changes the sign of the determinant of the four circles named in the paper;
 5. checks the polynomial identities of the two proofs.
The proofs themselves are in the paper; a program cannot replace them."""
import lzma, sys, json, os
from itertools import combinations, permutations, product
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_split import table, rotation, det4, sgn, moved

HERE = os.path.dirname(os.path.abspath(__file__))


def cyc(l):
    k = l.index(min(l))
    return l[k:] + l[:k]


def marked(C):
    """for each circle the cyclic list of (other circle, sides of this crossing point with respect to all circles; 0 on the two circles themselves)"""
    S = table(C)
    rot, _ = rotation(C)
    side = lambda i, j, e, k: 0 if k in (i, j) else S[min(i, j), max(i, j), e, k]
    return S, rot, [[(j, tuple(side(i, j, e, k) for k in range(6))) for j, e in rot[i]] for i in range(6)]


def automorphisms(C):
    """all (pi, eps, mirror) with: circle i -> pi[i], its inside becomes the outside if eps[i] = -1; the marked cyclic lists are carried into each other"""
    S, _, M = marked(C)
    least = lambda l: min(tuple(l[k:] + l[:k]) for k in range(len(l)))
    ref = [least(l) for l in M]
    P = {k[:2] for k in S}
    out = []
    for pi in permutations(range(6)):
        if {tuple(sorted((pi[i], pi[j]))) for i, j in P} != P:
            continue
        for mirror in (0, 1):
            for eps in product((1, -1), repeat=6):
                new = [None] * 6
                for i in range(6):
                    l = []
                    for j, s in M[i]:
                        t = [0] * 6
                        for k in range(6):
                            t[pi[k]] = s[k] * eps[k]
                        l.append((pi[j], tuple(t)))
                    # a circle is run with its inside on the left; this direction is reversed by a reflection or by exchanging inside and outside, not by both
                    if mirror ^ (eps[i] == -1):
                        l.reverse()
                    new[pi[i]] = least(l)
                if new == ref:
                    out.append((pi, eps, mirror))
    return out


def faces(C):
    """number of faces (Euler) and the map as cyclic lists of darts; returns the list of faces, each as a frozenset of (circle, position of the edge, side)"""
    _, rot, _ = marked(C)
    # edge n of circle i: from crossing point n to n + 1 in the counterclockwise order; its two sides: 'l' (inside) and 'r'
    where = {}
    for i in range(6):
        for n, (j, e) in enumerate(rot[i]):
            where[i, min(i, j), max(i, j), e] = n
    S = table(C)
    up = {}

    def find(a):
        while up.setdefault(a, a) != a:
            a = up[a]
        return a
    for i in range(6):
        for n, (j, e) in enumerate(rot[i]):
            if i > j:
                continue
            m = where[j, i, j, e]
            L, K = len(rot[i]), len(rot[j])
            # e = 0: run counterclockwise, circle i leaves the inside of j here and j enters the inside of i;  e = 1: the other way round
            a_in, a_out = (i, n - 1 if n else L - 1), (i, n)          # edges of i before and after the point
            b_in, b_out = (j, m - 1 if m else K - 1), (j, m)
            i_inside, i_outside = (a_in, a_out) if e == 0 else (a_out, a_in)      # part of i inside / outside of j
            j_inside, j_outside = (b_out, b_in) if e == 0 else (b_in, b_out)      # part of j inside / outside of i
            for x, y in (((*i_inside, 'l'), (*j_inside, 'l')), ((*i_inside, 'r'), (*j_outside, 'l')), ((*i_outside, 'l'), (*j_inside, 'r')), ((*i_outside, 'r'), (*j_outside, 'r'))):
                up[find(x)] = find(y)
    cl = {}
    for a in list(up):
        cl.setdefault(find(a), set()).add(a)
    return [frozenset(v) for v in cl.values()], rot


def face_action(C, g):
    """how the automorphism g permutes the faces"""
    pi, eps, mirror = g
    Fa, rot = faces(C)
    _, _, M = marked(C)
    img = {}                                                # (circle, position) of a crossing point -> its image
    for i in range(6):
        l = []
        for j, s in M[i]:
            t = [0] * 6
            for k in range(6):
                t[pi[k]] = s[k] * eps[k]
            l.append((pi[j], tuple(t)))
        back = mirror ^ (eps[i] == -1)
        n = len(l)
        tgt = M[pi[i]]
        fits = [r for r in range(n) if all(tgt[(r - k) % n if back else (r + k) % n] == l[k] for k in range(n))]
        img[i] = (fits, back, n)
    # the lists can agree in more than one position only if points are not distinguished by their marks; use the common map: try all choices and keep a consistent one
    for ch in product(*[img[i][0] for i in range(6)]):
        def edge(a):
            i, n, s = a
            back, L = img[i][1], img[i][2]
            m = (ch[i] - n - 1) % L if back else (ch[i] + n) % L
            t = s if eps[i] == 1 else ('r' if s == 'l' else 'l')
            return pi[i], m, t
        im = [frozenset(edge(a) for a in f) for f in Fa]
        if set(im) == set(Fa):
            return len(Fa), [Fa.index(f) for f in im]
    raise AssertionError('no action on the faces found')


def drawing_map(C):
    """the map of the drawing: {(vertex, place): (vertex, place)}, four places counterclockwise at each crossing point; places 0, 2 belong to the circle i < j"""
    rot, _ = rotation(C)
    # e = 0: counterclockwise order  i forward, j forward, i backward, j backward;   e = 1:  i forward, j backward, i backward, j forward
    place = lambda i, j, e, c, fwd: ((0 if fwd else 2) if c == i else ((1 if fwd else 3) if e == 0 else (3 if fwd else 1)))
    M = {}
    for c in range(6):
        l = rot[c]
        for n, (o, e) in enumerate(l):
            o2, e2 = l[(n + 1) % len(l)]
            v, w = (min(c, o), max(c, o), e), (min(c, o2), max(c, o2), e2)
            a, b = (v, place(*v, c, True)), (w, place(*w, c, False))
            M[a], M[b] = b, a
    return M


def code_map(line):
    """the map of a code: characters 2d, 2d + 1 are the vertex and the place of the other end of dart d; vertices are the characters from '0' on"""
    return {(d // 4, d % 4): (ord(line[2 * d]) - 48, ord(line[2 * d + 1]) - 48) for d in range(len(line) // 2)}


def isomorphic(A, B):
    """is there an isomorphism of the connected maps A and B, orientation kept or reversed"""
    if len(A) != len(B):
        return False
    a0 = next(iter(A))
    for b0 in B:
        for o in (1, -1):
            f, todo, good = {a0: b0}, [a0], True
            while todo and good:
                a = todo.pop()
                b = f[a]
                for x, y in ((A[a], B[b]), ((a[0], (a[1] + 1) % 4), (b[0], (b[1] + o) % 4))):
                    if x not in f:
                        f[x] = y
                        todo.append(x)
                    elif f[x] != y:
                        good = False
                        break
            if good and len(set(f.values())) == len(A):
                return True
    return False


def facts_concentric(C):
    """facts (1)-(5) for 95335 and 84467, and some that follow from them"""
    S = table(C)
    P = {k[:2] for k in S}
    pt = lambda i, j, k, v: all(S[min(i, j), max(i, j), e, k] == v for e in (0, 1))        # both crossings of i, j are inside (1) or outside (-1) of k
    d2 = lambda i, j: (C[i][0] - C[j][0]) ** 2 + (C[i][1] - C[j][1]) ** 2
    return {
        '1a: closed discs 0 and 4 disjoint': d2(0, 4) > (C[0][2] + C[4][2]) ** 2,
        '1b: 1, 2, 3, 5 cross 0 and 4': all(tuple(sorted((a, b))) in P for a in (0, 4) for b in (1, 2, 3, 5)),
        '2: closed disc 3 inside of disc 2': C[2][2] > C[3][2] and d2(2, 3) < (C[2][2] - C[3][2]) ** 2,
        '3: on 0 the arc of 1 is outside of 2 (and of 5)': pt(0, 1, 5, -1) and pt(0, 5, 1, -1) and pt(0, 1, 2, -1) and pt(0, 2, 1, -1),
        '3: on 0 the arc of 5 is inside of 3': pt(0, 5, 3, 1) and pt(0, 3, 5, -1),
        '4: on 4 the arc of 1 is inside of 2 (and outside of 5)': pt(1, 4, 5, -1) and pt(4, 5, 1, -1) and pt(1, 4, 2, 1) and pt(2, 4, 1, -1),
        '4: on 4 the arc of 5 is outside of 3': pt(4, 5, 3, -1) and pt(3, 4, 5, -1),
        '(follows) crossings of 1,2 and of 3,5 outside of 0': pt(1, 2, 0, -1) and pt(3, 5, 0, -1),
        '5: 1 and 5 cross': (1, 5) in P}


def facts_logpolar(C):
    """facts (1)-(5) for 92634"""
    S = table(C)
    P = {k[:2] for k in S}
    pt = lambda i, j, k, v: all(S[min(i, j), max(i, j), e, k] == v for e in (0, 1))
    rot, _ = rotation(C)
    arcs = {}
    for c, o in ((1, 3), (3, 1)):
        l = rot[c]
        k = l.index((o, 1))
        l = l[k:] + l[:k]
        m = l.index((o, 0))
        arcs[c] = ([j for j, _ in l[1:m]], [j for j, _ in l[m + 1:]][::-1])                # both read from the crossing e = 1 (p) to e = 0 (q)
    d2 = (C[2][0] - C[5][0]) ** 2 + (C[2][1] - C[5][1]) ** 2
    return {
        '1: p, q outside of 0, 2, 4, 5': (1, 3) in P and all(pt(1, 3, k, -1) for k in (0, 2, 4, 5)),
        '2: discs 2 and 5 disjoint': d2 > (C[2][2] + C[5][2]) ** 2,
        '3: 0 and 4 cross outside of 1 and 3': (0, 4) in P and pt(0, 4, 1, -1) and pt(0, 4, 3, -1),
        '4: order on circle 1': sorted(arcs[1]) == [[2, 0, 0, 2], [5, 5, 4, 4]],
        '4: order on circle 3': sorted(arcs[3]) == [[2, 2, 0, 0], [5, 4, 4, 5]],
        '5: R1+ inside, R1- outside of 3': pt(0, 1, 3, 1) and pt(1, 2, 3, 1) and pt(1, 4, 3, -1) and pt(1, 5, 3, -1),
        '5: R3+ inside, R3- outside of 1': pt(3, 4, 1, 1) and pt(3, 5, 1, 1) and pt(0, 3, 1, -1) and pt(2, 3, 1, -1)}


def identities():
    """the two identities, tested at more rational points than their degrees need (they are identities between rational functions)"""
    ok = True
    for s, k in product([F(n, 7) for n in range(-3, 4)], repeat=2):                          # f(s) = (1 - s^2)(1 - s^2 - k^2), f(X) = (k^2 + s^2) X^2 - 2 s X + 1 - k^2
        ok &= (k * k + s * s) * s * s - 2 * s * s + 1 - k * k == (1 - s * s) * (1 - s * s - k * k)
    for y, m, q in product([F(n, 13) for n in range(1, 13)], repeat=3):
        a = m * m / y
        z = q * q * (1 - m * m) / (a + y)
        if a * z == 1:
            continue
        S2 = y * (a + z) / (1 - a * z)
        ok &= (m + q) ** 2 - S2 * (1 + m * q) ** 2 == q * (1 - m * m) * (1 - q * q) * (2 * m * (a + y) + q * (a + y * m * m)) / ((a + y) * (1 - a * z))
    return ok


def main():
    D = json.load(open(os.path.join(HERE, 'symmetric.json')))
    codes = (lzma.open(sys.argv[1], 'rt') if sys.argv[1].endswith('.xz') else open(sys.argv[1])).read().split('\n') if len(sys.argv) > 1 else None
    gain = 0
    good = identities()
    print('identities of the two proofs:', good)
    for idx, C in D.items():
        C = [tuple(c) for c in C]
        A = automorphisms(C)
        other = [g for g in A if g != (tuple(range(6)), (1,) * 6, 0)]
        assert len(A) == 2 and len(other) == 1, A
        g = other[0]
        n, act = face_action(C, g)
        orbits = len({min(f, act[f]) for f in range(n)})
        q = (1, 2, 3, 5) if idx == '92634' else (0, 1, 4, 5)
        fa = facts_logpolar(C) if idx == '92634' else facts_concentric(C)
        d = det4(C, q)
        # the determinant for the changed labels: circle pi[i] is the old circle i; sign -1 if g reverses the orientation, -1 for each of the four circles whose inside is exchanged
        inv = [g[0].index(i) for i in range(6)]
        dg = det4([C[inv[i]] for i in range(6)], q)
        s = sgn(d)
        sg = sgn(dg) * (-1 if g[2] else 1)
        for i in q:
            sg *= g[1][inv[i]]
        print('\n%s: circles %s' % (idx, C))
        if codes:
            same = isomorphic(drawing_map(C), code_map(codes[int(idx)]))
            wrong = isomorphic(drawing_map(C), code_map(codes[int(idx) + 1]))
            good &= same and not wrong
            print('   the drawing has the map of line %s of the list: %s (of the next line: %s)' % (idx, same, wrong))
        print('   automorphism besides the identity: circles -> %s, inside kept %s, %s the orientation' % (g[0], g[1], 'reverses' if g[2] else 'keeps'))
        print('   faces %d, orbits of faces %d, gain %d' % (n, orbits, n - orbits))
        for k, v in fa.items():
            print('   %-55s %s' % (k, v))
        print('   det%s = %d; sign %+d, for the labels changed by g %+d' % (q, d, s, sg))
        good &= all(fa.values()) and s * sg == -1
        gain += n - orbits
    print('\nall checks passed:', good, '   total gain', gain)
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
