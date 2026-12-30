"""facts.py -- the strict inequalities that every realization of a state (A, key, Z, W) satisfies (proofs: ENDSTATES.tex, Section 1).

Conventions.  Q: a quadratic form of signature (3,1);  future = one nappe of the cone Q <= 0;  h_c: the linear form of the plane of c, negative on
the (future) points of the disc of c;  X(f, g, h) = the vector with e(X) = det[e, f, g, h] for every linear form e;  Q* = the form of the planes.
A chart gives vectors H_c with h_c = o_c * (positive) * H_c, o_c = +-1 not known.  o = the common sign with det[h_a h_b h_c h_d] = o * key sign * positive.
o' = the sign with  X(h_x, h_y, d) = o' * m * (d(E) L - d(L) E), m > 0, for two circles x, y that cross, E = the point (future vector) where x enters the disc of y,
L = where x leaves it, and every form d.

A fact is (name, expression, circles, globals, sign):  sign(expression) * prod(o_c, c in circles) * prod(globals) = sign.   Expressions (evaluated on the H_c):
  ('det', a, b, c, d)      det[H_a H_b H_c H_d]
  ('at', p, d)             H_d(F_p), F_p = the future vector of the point p
  ('QQ', t, u)             Q(X_t, X_u), X_t = X(H_a, H_b, H_c), t = (a, b, c), a < b < c
  ('QF', t, p)             Q(X_t, F_p)
  ('disc', x, y)           Q*(H_x, H_x) Q*(H_y, H_y) - Q*(H_x, H_y)^2
  ('dual', x, y)           Q*(H_x, H_y)
  ('ord', c, p, q, r)      the number n with det[v, F_p, F_q, F_r] = n H_c(v) for all v
  ('one',)                 1"""
import itertools
from arr import C6, PAIRS, TRIPLES, QUADS, perm_sign, key_sign, Bad


def combinatorial(S):
    """fut[t] = the sign f such that f * o' * X_t is in the future (t inside of the sphere or in Z);   rel = the relations (t, a, u, b):  a o' X_t > b o' X_u;   k = o * o' or 0"""
    fut = {}; node = {}; rel = set(); prod = set()
    def put(t, v):
        if fut.setdefault(t, v) != v: raise Bad(f'future {t}')
    lines = []
    for x, y in PAIRS:
        if not S.A.crosses(x, y): continue
        E, L = S.ends(x, y); D = [d for d in C6 if d not in (x, y)]; sg = {d: (S.sign_at(E, d), S.sign_at(L, d)) for d in D}
        lines.append((x, y, E, L, sg))
        for d, e in itertools.permutations(D, 2):
            # det[h_x h_y h_d h_e] = -e(X(h_x, h_y, h_d)) = -o' m (d(E) e(L) - d(L) e(E)):  the sign is known if the two products do not have opposite effect
            (p, q), (u, v) = sg[d], sg[e]; z = {n for n in (p * v, -q * u) if n}
            if len(z) == 1: prod.add(-z.pop() * key_sign(S.key, (x, y, d, e)))
    if len(prod) > 1: raise Bad('the signs of the minors do not fit the arrangement')
    k = prod.pop() if prod else 0                                                                  # o * o'
    for x, y, E, L, sg in lines:
        outside = []                                                                               # d with the same side at both ends
        for d, (p, q) in sg.items():
            t = tuple(sorted((x, y, d))); s = perm_sign((x, y, d))                                 # X(h_x, h_y, h_d) = s X_t
            if p * q < 0: put(t, s * p)                                                            # d(E) L - d(L) E = p (|d(E)| L + |d(L)| E)
            elif p == 0 and q: put(t, -s * q)                                                      # = -d(L) E
            elif q == 0 and p: put(t, s * p)                                                       # = d(E) L
            elif p == 0 and q == 0: raise Bad('a circle through both ends')
            else: outside.append((d, t, -s * p, p))                                                # = -p Y_d, Y_d = |d(L)| E - |d(E)| L
        on = {}                                                                                    # the ends that are points X_z:  E = X_t, L = X_t
        for name, P in (('E', E), ('L', L)):
            if P[0] == 'Z': on[name] = P[1]
        for d, t, a, _ in outside:
            if 'E' in on: rel.add((on['E'], 'fut', t, a))                                          # E > Y_d
            if 'L' in on: rel.add((t, a, on['L'], 'past'))                                         # Y_d > -L
        for (d, t, a, p), (e, u, b, q) in itertools.permutations(outside, 2):
            # Y_d > Y_e  iff  |d(L)| |e(E)| > |d(E)| |e(L)|  iff  p q o o' key(x y d e) > 0
            if k and p * q * k * key_sign(S.key, (x, y, d, e)) > 0: rel.add((t, a, u, b))
    rel = {(t, fut[t] if a == 'fut' else a, u, -fut[u] if b == 'past' else b) for t, a, u, b in rel}
    rel |= {(u, -b, t, -a) for t, a, u, b in rel}                                                  # a > b  implies  -b > -a
    while True:
        after = {}
        for t, a, u, b in rel: after.setdefault((t, a), set()).add((u, b))
        new = {(t, a, w, c) for t, a, u, b in rel for w, c in after.get((u, b), ())} - rel
        if not new: break
        rel |= new
    if any(t == u for t, _, u, _ in rel): raise Bad('a cycle in the order')
    return fut, rel, k


def facts(S, named, basis=(), with_order=True):
    """the facts of the state S.   named: the points of the position (names of S.points) for which the chart gives vectors;  basis: names of points for the facts QF"""
    A, key = S.A, S.key; out = []; fut, rel, k = combinatorial(S)
    add = lambda name, expr, circles, glob, sign: out.append((name, expr, tuple(circles), tuple(glob), sign))
    for q in QUADS: add(('minor',) + q, ('det',) + q, q, ('o',), key_sign(key, q))
    if k: add(('k',), ('one',), (), ('o', "o'"), k)
    for p in named:
        for d in C6:
            s = S.sign_at(p, d)
            if s: add(('side', p, d), ('at', p, d), (d,), (), s)
    cells = [f[0] for f in A.faces() if not any(f[0] == m and tuple(sorted(c for c, _ in f[1])) == t for t, m in S.Z + S.W)]
    if len(cells) != len(A.faces()) - len(S.Z) - len(S.W): raise Bad('cells')
    for t in TRIPLES:
        if t in S.z: continue
        inside = len({tuple(m[c] for c in t) for m in cells}) == 8
        if any(set(w) <= set(t) for w in S.w) and inside: raise Bad('a triple point on a tangent')
        add(('ball',) + t, ('QQ', t, t), (), (), -1 if inside else 1)
        if inside != (t in fut): raise Bad(f'inside {t}')
    pairs = {}
    for t, u in itertools.combinations(sorted(fut), 2): pairs[t, u] = -fut[t] * fut[u]
    for t, a, u, b in rel:
        if pairs.setdefault((t, u) if t < u else (u, t), a * b) != a * b: raise Bad('two signs for Q(X, X)')
    for (t, u), s in pairs.items(): add(('causal', t, u), ('QQ', t, u), t + u, (), s)
    for t, f in fut.items():
        for p in basis:
            if p != ('Z', t): add(('future', t, p), ('QF', t, p), t, ("o'",), -f)
    for x, y in PAIRS:
        if S.touching(x, y):
            m = dict(S.W)[x, y]; a, b = m[x], m[y]                                                 # the digon that is a point has the sides a, b:  the regions with these sides have no common point
        else:
            add(('pair', x, y), ('disc', x, y), (), (), 1 if A.crosses(x, y) else -1)
            if A.crosses(x, y): continue
            miss = {(0, 0), (0, 1), (1, 0), (1, 1)} - A.signvectors((x, y))
            if len(miss) != 1: raise Bad('non-crossing pair')
            (a, b), = miss
        # the region of side a is {-h > 0} for a = 1, {h > 0} for a = 0;  Q*(s h_x, s' h_y) < 0 for the disjoint regions
        add(('inner', x, y), ('dual', x, y), (x, y), (), -1 if a == b else 1)
    for c in C6: add(('real', c), ('dual', c, c), (), (), 1)
    if with_order:
        for c in C6:
            L = sorted((S.points[p]['pos'][c], p) for p in named if c in S.points[p]['pos'])
            if len({x for x, _ in L}) != len(L): raise Bad('places on a circle')
            for p, q, r in itertools.combinations([p for _, p in L], 3): add(('order', c, p, q, r), ('ord', c, p, q, r), (c,), ("o'",), -1)
    names = [f[0] for f in out]
    if len(set(names)) != len(names): raise Bad('names')
    return out
