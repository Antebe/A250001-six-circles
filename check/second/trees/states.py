"""states.py -- the combinatorial side of a state (A, key, Z, W): special faces, cells of the position, resolutions, possible
first events, ends of a motion, isomorphisms.  Written by the second referee from the proofs in TREES.tex.
Used from the first referee (../keyflow/kf.py, no repository code): the class LA of labelled arrangements, flip / collapse / create,
the list of the events of one drawing (kf.events) and the transport of keys.  kf.read_angdump calls ./angdump4 for the labelling.
A name of a face is (circles in order, sides);  Z, W are frozensets of names."""
import sys, os, itertools, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'keyflow'))
import kf
from kf import LA, flip, collapse, create

ROOT = kf.ROOT; REPO = kf.REPO


class Refuse(Exception):
    """the state logic does not confirm the step"""


def face_name(m, F): return tuple(sorted(x[0] for x in F)), tuple(m)


def find_face(A, nm):
    L = [F for m, F in A.faces() if len(F) == len(nm[0]) and face_name(m, F) == nm]
    if len(L) != 1: raise Refuse(f'the face {nm} occurs {len(L)} times')
    return L[0]


def crossing_id(A, c, i):
    """a crossing as (small circle, large circle, does the small one enter the large one there)"""
    d, e = A.seq[c][i % len(A.seq[c])]; return (c, d, e) if c < d else (d, c, 1 - e)


def ends_of_edge(A, c, i): return crossing_id(A, c, i), crossing_id(A, c, i + 1)


def special(A, Z, W):
    """{name: face} for the faces of the state;  None if two of them have a common vertex, or a z contains a w: no position realizes this"""
    T = {}
    for nm in list(Z) + list(W):
        if len(nm[0]) != (3 if nm in Z else 2) or len(set(nm[0])) != len(nm[0]): raise Refuse('not a triangle / digon')
        T[nm] = find_face(A, nm)
    if len({z for z, _ in T}) != len(T): raise Refuse('two faces of the state have the same circles')
    V = [{v for c, i, _ in F for v in ends_of_edge(A, c, i)} for F in T.values()]
    if sum(map(len, V)) != len(set().union(*V)) if V else False: return None
    if any(set(w) <= set(z) for w, _ in W for z, _ in Z): return None
    return T


def proper(A, W):
    """the pairs of circles that cross at the position (not only touch)"""
    t = {frozenset(w) for w, _ in W}; return {(c, d) for c, d in A.crossing_pairs() if frozenset((c, d)) not in t}


def cells(A, T):
    """the cells of the position: [(sides, {circle: number of its arcs on the boundary})].  The special faces are points.
    An edge of a special face is a point; the two arcs of d beside the edge of c of a digon {c, d} are one arc (c only touches d there)"""
    dead = {}
    for (circles, _), F in T.items():
        for c, i, _ in F: dead[c, i] = circles
    out = []
    for m, F in A.faces():
        if face_name(m, F) in T and T[face_name(m, F)] == F: continue
        n = collections.Counter(c for c, i, _ in F if (c, i) not in dead); L = len(F)
        for k, (c, i, _) in enumerate(F):
            z = dead.get((c, i))
            if z is not None and len(z) == 2:
                d = (set(z) - {c}).pop()
                if F[(k - 1) % L][0] != d or F[(k + 1) % L][0] != d: raise Refuse('cell beside a digon')
                if L > 2: n[d] -= 1                                                               # L = 2: d is a whole circle, one arc
        out.append((tuple(m), n))
    if len(out) != sum(map(len, A.seq.values())) // 2 + 2 - len(T): raise Refuse('number of cells')
    return out


def resolutions(A, T):
    """[(set of changed faces, arrangement)]: every subset of the triangles turned over and of the digons removed; the first one is A"""
    out = []; names = sorted(T, key=lambda x: (len(x[0]), x))
    for bits in itertools.product((0, 1), repeat=len(names)):
        B = A; S = frozenset(x for x, b in zip(names, bits) if b)
        for x in names:
            if x in S: F = find_face(B, x); B = flip(B, F) if len(x[0]) == 3 else collapse(B, F)
        out.append((S, B))
    return out


# ------------------------------------------------------------------ ends of a motion without an event

def rate(m, a, b, D):
    """the sign of d/dt Q_t = +- h_a h_b on a cell (h_c < 0 on the disc, m[c] = 1): -1 where the ball grows"""
    s = 1 if m[a] == m[b] else -1
    return s if D == 0 else -s


def possible_ends(A, T, Z, W, p):
    """the ends of the motion of a generic position that the necessary conditions of TREES.tex allow; [] = the motion must have an event"""
    a, b, D = p; C = cells(A, T); sides = {m for m, _ in C}; X = proper(A, W); Wp = {frozenset(w) for w, _ in W}; out = []
    if D >= 2:                                                                                    # b arrives at a: the strip
        swept = [(m, n) for m, n in C if (m[a] != m[b]) == (D == 2)]                              # h_b +- t h_a = 0 for a t > 0
        if all(n[b] == 1 and n[a] <= 1 for m, n in swept): out.append('strip')
        return out
    opposite = lambda keep=None: any(rate(m, a, b, D) < 0 and tuple(v if c == keep else 1 - v for c, v in enumerate(m)) in sides for m in sides)
    if a == b:
        if D == 1: return ['cone'] if opposite() else []
        if T: return ['disc']                                                                     # not used for states with special faces
        return ['disc'] if all(tuple(1 - v if c == a else v for c, v in enumerate(m)) in sides for m in sides) else []
    for c in range(6):
        if frozenset((a, c)) in Wp and frozenset((b, c)) in Wp and flat_possible(A, T, W, p, c, sides): out.append(('flat', c))
    if (a, b) in X: wedge = False
    else:                                                                                         # three of the four pairs of sides occur; the middle one is beside both others
        S = {(m[a], m[b]) for m in sides}
        if len(S) != 3: raise Refuse('sides of a and b')
        mid, = [s for s in S if (1 - s[0], s[1]) in S and (s[0], 1 - s[1]) in S]
        mm = [0] * 6; mm[a], mm[b] = mid; wedge = rate(mm, a, b, D) < 0                          # the ball grows between a and b
    if wedge:
        if all((c, d) in X for c in range(6) for d in range(6) if c != d and c not in (a, b) and d not in (a, b)): out.append('wedge')
    elif opposite(): out.append('cone')
    return out


def flat_possible(A, T, W, p, c, sides):
    """c touches a (at P) and b (at P') and the sphere changes: can c become the double segment P P'?  (Lemma 'flat circle')"""
    a, b, D = p; L = A.seq[c]; n = len(L)
    if any(c in w and a not in w and b not in w for w, _ in W): raise Refuse('a third circle touches a flat circle')
    edge = {}
    for (w, _), F in T.items():
        if len(w) == 2 and c in w: edge[(set(w) - {c}).pop()] = next(i for d, i, _ in F if d == c)
    i = edge[a]; j = (edge[b] - i) % n; tok = [L[(i + k) % n] for k in range(n)]                 # the digon edges are i -> i+1 and i+j -> i+j+1
    if [t[0] for t in (tok[0], tok[1], tok[j], tok[(j + 1) % n])] != [a, a, b, b]: raise Refuse('digons on a flat circle')
    one, two = tok[2:j], tok[j + 2:]
    if [t[0] for t in one] != [t[0] for t in two][::-1]: return False                             # the circles cross the segment one after the other
    ua, ub = A.side(c, i + 1, a), A.side(c, i + 1, b)                                              # the sides of c (away from the digons) for a and b
    inside = [0] * 6; inside[a], inside[b] = ua, ub
    if rate(inside, a, b, D) < 0: return False                                                    # the ball has to shrink on the disc of c
    want = {a: ua, b: 1 - ub}; want.update({d: e for d, e in one})                                 # the sides of the points of the line P P' beyond P'
    thick = {A.side(d, k, c) for d in range(6) if d != c for k in range(len(A.seq[d])) if A.seq[d][k][0] != c or A.seq[d][(k + 1) % len(A.seq[d])][0] != c}
    # the crossings that are not on c are all on the thick side of c; the cells near K and -K too
    for m in sides:
        if rate(m, a, b, D) < 0 and thick <= {m[c]} and all(m[d] == e for d, e in want.items()) and tuple(v if d == c else 1 - v for d, v in enumerate(m)) in sides: return True
    return False


# ------------------------------------------------------------------ isomorphisms

def partner(A):
    """{(c, i): (d, j)}: the same crossing on the other circle"""
    out = {}
    for c, L in A.seq.items():
        for i, (d, e) in enumerate(L): out[c, i] = d, A.seq[d].index((c, 1 - e))
    return out


def isos(A, B):
    """all (P, O, mirror): circle c of A goes to the circle P[c] of B, its disc to the disc (O[c] = 1) or to the outside (-1)"""
    if sorted(map(len, A.seq.values())) != sorted(map(len, B.seq.values())): return []
    pa, pb = partner(A), partner(B); out = []
    for mir in (1, -1):
        for q in range(6):
            for j0 in range(len(B.seq[q])):
                for o in (1, -1):
                    P = {0: q}; O = {0: o}; off = {0: j0}; st = [0]; ok = len(A.seq[0]) == len(B.seq[q])
                    while st and ok:
                        c = st.pop(); L, M = A.seq[c], B.seq[P[c]]; n = len(L); r = O[c] * mir            # r = -1: the way along the circle is reversed
                        for i in range(n):
                            i2 = (off[c] + r * i) % n; (d, e), (d2, e2) = L[i], M[i2]; od = 1 if (e if r == 1 else 1 - e) == e2 else -1
                            (_, k), (_, k2) = pa[c, i], pb[P[c], i2]
                            if d not in P:
                                if d2 in P.values() or len(A.seq[d]) != len(B.seq[d2]): ok = False; break
                                P[d], O[d] = d2, od; off[d] = (k2 - od * mir * k) % len(A.seq[d]); st.append(d)
                            elif P[d] != d2 or O[d] != od or (off[d] + od * mir * k - k2) % len(A.seq[d]): ok = False; break
                    if ok and len(P) == 6 and all(B.ins[P[c], P[d]] == (v if O[d] == 1 else 1 - v) for (c, d), v in A.ins.items()):
                        x = tuple(P[c] for c in range(6)), tuple(O[c] for c in range(6)), mir == -1
                        if x not in out: out.append(x)
    return out


def map_face(nm, P, O):
    z, m = nm; r = [None] * 6
    for c in range(6): r[P[c]] = m[c] if O[c] == 1 else 1 - m[c]
    return tuple(sorted(P[c] for c in z)), tuple(r)


def turned(nm):
    """the name of the triangle after it has been turned over"""
    z, m = nm; return z, tuple(1 - v if c in z else v for c, v in enumerate(m))


def match_state(S, R):
    """all isomorphisms of the state S (with some of the triangles turned over) onto the state R; states = (A, key, Z, W)"""
    (A, k, Z, W), (B, q, Y, U) = S, R; out = []
    T = special(A, Z, W)
    if T is None or special(B, Y, U) is None: raise Refuse('faces with a common vertex')
    if (len(Z), len(W)) != (len(Y), len(U)): return []
    for n in range(len(Z) + 1):
        for s in itertools.combinations(sorted(Z), n):
            C = A
            for z in s: C = flip(C, find_face(C, z))
            Zs = {turned(z) if z in s else z for z in Z}
            for P, O, mir in isos(C, B):
                if kf.carry(k, P, O) == q and {map_face(z, P, O) for z in Zs} == set(Y) and {map_face(w, P, O) for w in W} == set(U): out.append((P, O, mir))
    return out


# ------------------------------------------------------------------ one pencil

def keeps(Z, W, p):
    a, b, D = p
    if D < 2: return all(a in z or b in z for z, _ in list(Z) + list(W))
    return all(b not in z or a in z for z, _ in Z) and all(b not in w or set(w) == {a, b} for w, _ in W)


def legal(p):
    a, b, D = p; return all(type(v) is int for v in p) and 0 <= a < 6 and 0 <= b < 6 and D in (0, 1, 2, 3) and (a <= b if D < 2 else a != b)


def possible_events(S, p, dead, force=()):
    """the first events that remain for a generic realization of S = (A, key, Z, W), as {name: next state};  Refuse if the pencil is not allowed.
    dead(LA, key): is this node known to be dead?   force: names that are treated also if they are dead or not in every list (to look at all branches)"""
    A, k, Z, W = S; a, b, D = p; z3 = {z for z, _ in Z}; w2 = {w for w, _ in W}
    if not legal(p): raise Refuse('pencil')
    if not keeps(Z, W, p): raise Refuse('the pencil does not keep the state')
    T = special(A, Z, W)
    if T is None: raise Refuse('impossible state')
    if not all(B.connected() for _, B in resolutions(A, T)): raise Refuse('a resolution is not connected')
    X = proper(A, W)
    if any(not any((c, d) in X for d in range(6)) for c in range(6)): raise Refuse('a circle crosses no other one')
    ends = possible_ends(A, T, Z, W, p)
    if ends: raise Refuse(f'the motion can end without an event: {ends}')
    lists = []
    for s, B in resolutions(A, T):
        E = {}
        for nm, C, q in kf.events(B, k, p)[1]: E.setdefault(tuple(nm), []).append((C, q))
        for kind, c, _ in E:
            if kind == 'minor' and any(set(z) <= set(c) for z in z3): raise Refuse('excluded event: a fourth circle at a triple point')
            if kind == 'collapse' and any(set(c) <= set(z) for z in z3): raise Refuse('excluded event: contact at a triple point')
            if kind == 'flip' and any(set(w) <= set(c) for w in w2): raise Refuse('excluded event: a circle at a point of contact')
            assert not (kind == 'flip' and c in z3 or kind in ('collapse', 'create') and c in w2)      # they do not change along the pencil
        lists.append(E)
    out = {}
    for x in sorted(set.intersection(*map(set, lists)) | {x for x in force if x in lists[0]}, key=repr):
        kind, c, m = x
        if kind == 'flip' and any(sum(set(d) <= set(z) for z in z3) > 1 for d in itertools.combinations(c, 2)): continue      # three zeros on a line
        if x not in force and any(all(C is not None and dead(C, q) for C, q in E[x]) for E in lists): continue
        if len(lists[0][x]) != 1: raise Refuse(f'the event {x} is not unique')
        (C, q), = lists[0][x]
        if kind == 'minor': new = A, q, Z, W
        elif kind == 'flip': new = A, k, Z | {(c, m)}, W
        elif kind == 'collapse': new = A, k, Z, W | {(c, m)}
        else:
            if C is None: raise Refuse('creation without a connected arrangement')
            new = C, k, Z, W | {(c, tuple(1 - v if e in c else v for e, v in enumerate(m)))}
        if special(new[0], new[2], new[3]) is not None: out[x] = new                              # None: the face has a vertex in common with Z or W, impossible
    return out


def without(S, circles, turn):
    """the state without the condition of these circles, turn = 1: with its face turned over / removed"""
    A, k, Z, W = S; y = [x for x in Z | W if x[0] == tuple(circles)]
    if len(y) != 1: raise Refuse('drop: no such face')
    y = y[0]
    if special(A, Z, W) is None: raise Refuse('impossible state')
    if turn: F = find_face(A, y); A = flip(A, F) if y in Z else collapse(A, F)
    if not A.connected(): raise Refuse('not connected')
    return A, k, Z - {y}, W - {y}
