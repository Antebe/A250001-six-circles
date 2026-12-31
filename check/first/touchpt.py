"""touchpt.py: positions of six circles with triple points and circles that touch, and that do not exist: the last states of the trees of degen.py.
proved(n) checks the proof proofs/keyflow/touchpt/n.json.gz and returns the lemma for degen.py: its state (A, key, Z, W), and a test for the samples of a set M of positions.

What is shown: if the test accepts all samples of M, then no generic p in M realizes the state (degen.py, 1. and 2.).  Assume that p does.
1. The chart.  X_z, z in Z, and T_w, w in W, are points of the sphere, all different.  We write X_z for both.  Four of them are the basis V0 .. V3, as vectors in the future (one of the two cones of Q <= 0), so Q(Vi, Vj) = -q_ij with q_ij > 0.  A circle is the vector of the values of its plane at V0 .. V3.
   The steps construct the other points and all circles in the same way for every position;  x0, x1, .. are the parameters.
     circle c, conditions, F:  a condition is a point X_z, z with c, or the line L_w for w = {c, d}, when d is known already:  a circle that touches d at X_w contains L_w = the tangent of d there, the line of X_w and of a second point y of d with Q(y, X_w) = 0.
       r conditions leave 4 - r dimensions.  F = 4 - r positions, B_f = the solution that is 0 at the others of F: c = sum of x_f B_f, or for r = 3 the only solution.  Common factors of all entries are taken out.  c -> -c changes the sign of all its x_f, so the first one is positive.
     point z on the circle c:  X_y is another point of c, a and b are two vectors of its plane.  X_z is on the line of X_y and d = u a + v b, so it is a multiple of Q(d, d) X_y - 2 Q(X_y, d) d.  The parameters are u and v, only their quotient matters, so u > 0.
     point z = {c, d, ..}, second:  X_y is the other point of c and d, Y any other vector on the line L_cd:  X_z is a multiple of Q(Y, Y) X_y - 2 Q(X_y, Y) Y.
     One step can have one condition more than unknowns.  It is left out and gives an equation E = 0 for the parameters:
       circle with four conditions:  c = the plane of the first three.      point / second when another circle e of z is known:  E = e(X_z).
       triple z:  X_z = the point of three known planes, E = Q(X_z, X_z).
       touch w = {a, b}, both known:  the plane u = Q*(a, b) a - Q*(a, a) b (Q* = the form of the planes) has Q*(u, a) = 0, and Q*(u, u) = Q*(a, a) E, E = Q*(a, a) Q*(b, b) - Q*(a, b)^2 = 0:  it touches the sphere at T_w, so T_w = the pole of u.
       "solve" gives an irreducible factor f of E.  If E / f is not 0 at the samples, then it is not 0 at p, so f = 0 at p.  All other identities (points on the sphere, points on circles) are tested modulo f.
       If f = A + B t for a parameter t and A, B are not 0 at the samples, then t = -A / B at p:  a polynomial g = t^m (g_0 + g_1 t + .. + g_k t^k) becomes g_0 B^k - g_1 A B^(k-1) + .., = B^k g / t^m at p;  if k is odd this is multiplied with B, or with -A = B t.   So t is gone, and there is one more fact: t = -A B / B^2.
       Or a direction w (integers), f = A + B, where A and B are the parts of f with the degrees a, a + 1 (the degree of x_i is w_i):  in the same way g = the sum of its parts g_i becomes g_0 B^k - g_1 A B^(k-1) + .. = B^k g at p, because -A = B there.
   At every step some vectors have to be independent and some numbers have to be different from 0 (also all parameters).  These are polynomials on M with integer coefficients (q and the parameters are rational functions on M), so it is enough that they are not 0 modulo Pr at the samples of M (all of them, see degen.py, 2.):  then they are not 0 at p.
2. The facts.  By the test the conditions are independent at the samples (`free`), so they are at p, and M is smooth there.  So there are positions p_r -> p with Q_r(X_z, X_z) = 0 for z in Z, where every w is a small digon:  drawings with the arrangement A and five or fewer triple points, as in fivept.py.
   h_c = o_c c with unknown signs o_c;  o = the common sign of the minors;  o' = the sign in `causal` of fivept.py;  n_z = the sign with n_z X_z in the future.  The facts say that certain polynomials in q, x have certain signs (up to these unknown signs).
   They hold at p_r for the same planes (T_w replaced by a corner of the small digon), so at p with >= in place of >.  Then they hold at p, because the polynomials are not 0 at the samples.
     inner      x, y do not cross or touch:  one of the four regions h_x, h_y > 0 or < 0 is missing (or the digon w that is a point), say s h_x > 0, s' h_y > 0:  two disks without a common point inside, so Q*(s h_x, s' h_y) < 0.
     det, q     Q has one negative direction;  q_ij > 0
     minor, second, causal, ball, pair, real   see fivept.py;   second also gives a vector of the sphere in the future up to the sign n = -Q(P, X_z) n_z
     side       X_z, T_w and the second points are on the sides of the circles which the arrangement shows
     future     Q(X_t, Vi) has the sign that follows from `causal`, and k = - o o'
     order      Three points a, b, d of the sphere in this cyclic order on the circle c (its disk on the left):  the plane N = cof(a, b, d) is - o' h_c times a positive number.  Let N(P) = D = det(P, a, b, d) for a vector P with h_c(P) = 1:  N = D h_c.
                Let y be the circle through a and d with b in its disk and e a plane through b and d with e(a) > 0:  c enters the disk of y at a and leaves it at d, so X_cye = o' m d, m > 0.  For f with f(d) = 1 and f = 0 at P, a, b:
                o' m = f(X_cye) = det(f, c, y, e) = -(a positive number) / D  (in the dual basis).  So D has the sign -o'.
3. The cases.  Every fact says that a product of irreducible polynomials, parameters and unknown signs is positive or negative:  a linear equation over GF(2) for the signs.  Polynomials whose terms have the same sign are known when the signs of the parameters are.
   `cases` goes through all signs of the parameters, and of the unknown signs if polynomials with unknown sign are left, and drops the contradictions.  In every case that is left the parameters are replaced by positive ones, and the certificate shows that the inequalities have no solution (posit.py).

File: {"map", "key", "Z": [[circles, sides], ..], "W": .., "base": [four points], "steps": [["circle", c, conditions, F], ["point", z, c, y, a, b], ["second", z, c, d, y, i], ["triple", z], ["touch", {a, b}, a, b]], "cases": {name: certificate},
  "solve": {"factor": [[coefficient, exponents], ..], "for": the number of the parameter, or "dir": w}};
  points are lists of circles;  a condition is a point or ["t", w, i] (y = the vector on the tangent and in the i-th coordinate plane);  a, b are points or ["v", i, j] for the vector c_j V_i - c_i V_j."""
import sys, os, json, gzip, itertools, functools, math
from flint import fmpz_mpoly_ctx, nmod_mat, Ordering
import keyverify as V, limit, fivept, degen, posit
from limit import TRI, PAIRS, Bad
from degen import Pr

DIR = os.environ.get('TOUCHDIR', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'proofs', 'keyflow', 'touchpt'))
QI = {p: n for n, p in enumerate(itertools.combinations(range(4), 2))}; VAR = [f'q{i}{j}' for i, j in QI] + [f'x{i}' for i in range(24)]; C = fmpz_mpoly_ctx.get(VAR, Ordering.degrevlex); GEN = C.gens(); I1, O1 = C.constant(1), C.constant(0)
UNIT = [[I1 if i == j else O1 for j in range(4)] for i in range(4)]
from fivept import det3, cof, one


def dot(x, y): return sum((p * q for p, q in zip(x, y)), O1)
def q_(i, j): return O1 if i == j else GEN[QI[min(i, j), max(i, j)]]
def Q(x, y): return -sum((GEN[n] * (x[i] * y[j] + x[j] * y[i]) for (i, j), n in QI.items()), O1)
GRAM = [[-q_(i, j) for j in range(4)] for i in range(4)]; ADJ = [[(-1) ** (i + j) * det3([[GRAM[r][s] for s in range(4) if s != j] for r in range(4) if r != i]) for j in range(4)] for i in range(4)]; DET = dot(GRAM[0], ADJ[0])
def QD(x, y): return -sum((x[i] * y[j] * ADJ[i][j] for i in range(4) for j in range(4)), O1)
def comb(*L): return [sum((s * x[i] for s, x in L), O1) for i in range(4)]
def second(P, Y): return comb((Q(Y, Y), P), (-2 * Q(P, Y), Y))
def content(L): return functools.reduce(lambda x, y: x.gcd(y), [x for H in L for x in H])


def prim(H):
    g = content([H])
    if g == 0: raise Bad('a vector is 0')
    return [x / g for x in H]


# ---------------------------------------------------------------- numbers modulo Pr

def at(p, v): return sum(int(c) * math.prod(pow(x, int(e), Pr) for x, e in zip(v, m) if e) for m, c in p.to_dict().items()) % Pr


def multiple(x, y): return any(x) and any(y) and all((x[i] * y[j] - x[j] * y[i]) % Pr == 0 for i, j in QI)


# ---------------------------------------------------------------- the chart

class Chart:
    """H[c], X[z]: polynomial vectors;  todo: what has to be true at the samples;  gauge: the positive parameters"""
    def __init__(s, d, Z, W):
        tup = lambda z: tuple(map(int, z)); s.P = sorted(z for z, _ in Z) + sorted(w for w, _ in W); s.Z, s.W = {z for z, _ in Z}, {w for w, _ in W}; s.base = [tup(z) for z in d['base']]; s.n = 6; s.H = {}; s.todo = []; s.gauge = []; s.E = None; v = d.get('solve'); s.f = C.from_dict({tuple(e): c for c, e in v['factor']}) if v else None
        if len(set(s.base)) != 4 or not set(s.base) <= set(s.P): raise Bad('basis')
        s.X = {z: UNIT[i] for i, z in enumerate(s.base)}
        for t in d['steps']:
            if t[0] == 'circle': s.circle(t[1], t[2], t[3])
            elif t[0] == 'point': s.point(tup(t[1]), t[2], tup(t[3]), t[4], t[5])
            elif t[0] == 'second': s.second(tup(t[1]), t[2], t[3], tup(t[4]), t[5])
            elif t[0] == 'triple': s.triple(tup(t[1]))
            elif t[0] == 'touch': s.touch(tup(t[1]), t[2], t[3])
            else: raise Bad('step')
        if set(s.H) != set(range(6)) or set(s.X) != set(s.P): raise Bad('a circle or a point is missing')
        if (s.E is None) != (v is None): raise Bad('equation')
        if v: s.rest, r = divmod(s.E, s.f); s.var, s.dir = v.get('for'), v.get('dir'); s.direction(); s.parts = s.split(s.f)
        if v and (r != 0 or len(s.parts[1]) != 2 or s.parts[0]): raise Bad('equation')
        if v and [int(e) for _, e in s.f.factor()[1]] != [1]: raise Bad('the factor is not irreducible')

    def direction(s):
        """exactly one of the number of a parameter and an integer vector that is not 0"""
        n = lambda x: type(x) is int
        if s.dir is None: ok = n(s.var) and 0 <= s.var < len(VAR)
        else: ok = s.var is None and type(s.dir) is list and len(s.dir) == len(VAR) and all(map(n, s.dir)) and any(s.dir)
        if not ok: raise Bad('direction')

    def zero(s, x): return x == 0 or s.f is not None and divmod(x, s.f)[1] == 0

    def equation(s, E):
        if s.f is None or s.E is not None or E == 0: raise Bad('equation')
        s.E = E

    def split(s, g):
        """(m, [g_0, .., g_k]) without t^m, or the parts for the direction"""
        d = {}; w = s.dir or [int(i == s.var) for i in range(len(VAR))]
        for m, c in g.to_dict().items(): m = tuple(map(int, m)); d.setdefault(sum(x * y for x, y in zip(m, w)), {})[m if s.dir else tuple(0 if i == s.var else e for i, e in enumerate(m))] = c
        m = min(d); return 0 if s.dir else m, [C.from_dict(d.get(i, {})) for i in range(m, max(d) + 1)]

    def solved(s, F):
        """the facts without t"""
        if s.f is None: return F
        A, B = s.parts[1]; t = [VAR[s.var]] if s.dir is None else []; by = len(B) <= len(A); out = {'solve': (-A * B, t, 1)}
        for n, (g, un, sg) in F.items(): m, L = s.split(g); k = len(L) - 1; r = sum((x * (-A) ** i * B ** (k - i) for i, x in enumerate(L)), O1); out[n] = (r * (B if by else -A), un + t * (m + (not by)), sg) if k % 2 else (r, un + t * m, sg)
        return out

    def new(s): s.n += 1; return s.n - 1

    def circle(s, c, conditions, F):
        if c in s.H: raise Bad('the circle is known')
        R = []
        for t in conditions:
            w = tuple(t[1] if t[0] == 't' else t)
            if c not in w or w not in s.X: raise Bad('condition')
            if t[0] != 't': R.append(s.X[w]); continue
            d, = set(w) - {c}
            if w not in s.W: raise Bad('no tangent')
            R.append(prim(cof([s.H[d], [Q(s.X[w], e) for e in UNIT], UNIT[t[2]]])))
        if len(R) == 4:
            i = F; T = R[:i] + R[i + 1:]; H = s.H[c] = prim(cof(T)); s.equation(dot(H, R[i])); s.todo.append(('circle', c, T, [], [], [])); return
        r = len(R); F = list(F)
        if r > 3 or len(set(F)) != 4 - r or F != sorted(F): raise Bad('free positions')
        B = [cof(R + [UNIT[j] for j in F if j != f]) for f in F]; x = []
        if r == 3: H = prim(B[0])
        else:
            g = content(B)
            if g == 0: raise Bad('conditions')
            B = [[y / g for y in b] for b in B]; x = [s.new() for _ in F]; H = comb(*((GEN[i], b) for i, b in zip(x, B))); s.gauge.append(x[0])
        if any(dot(H, y) != 0 for y in R): raise Bad('circle')
        s.H[c] = H; s.todo.append(('circle', c, R, F, B, x))

    def on(s, c, z): return c in z and z in s.X

    def point(s, z, c, y, a, b):
        if z in s.X or z not in s.P or c not in z or c not in s.H or not s.on(c, y): raise Bad('point')
        def vec(a):
            if a[0] == 'v': _, i, j = a; return comb((s.H[c][j], UNIT[i]), (-s.H[c][i], UNIT[j]))
            if not s.on(c, tuple(a)): raise Bad('point')
            return s.X[tuple(a)]
        a, b = vec(a), vec(b); u, v = s.new(), s.new(); s.gauge.append(u); X = prim(second(s.X[y], comb((GEN[u], a), (GEN[v], b))))
        if not all(map(s.zero, (dot(s.H[c], X), dot(s.H[c], s.X[y]), Q(X, X)))): raise Bad('point')
        for e in z:
            if e != c and e in s.H: s.equation(dot(s.H[e], X))
        s.X[z] = X; s.todo.append(('point', z, s.X[y], a, b, u, v))

    def second(s, z, c, d, y, i):
        if z in s.X or z not in s.P or not {c, d} <= set(z) or c == d or not s.on(c, y) or d not in y or not {c, d} <= set(s.H): raise Bad('second point')
        Y = cof([s.H[c], s.H[d], UNIT[i]]); X = prim(second(s.X[y], Y))
        if not s.zero(Q(X, X)): raise Bad('second point')
        for e in z:
            if e not in (c, d) and e in s.H: s.equation(dot(s.H[e], X))
        s.X[z] = X; s.todo.append(('second', z, s.X[y], Y))

    def triple(s, z):
        if z in s.X or z not in s.Z or not set(z) <= set(s.H): raise Bad('triple')
        T = [s.H[c] for c in z]; X = s.X[z] = prim(cof(T)); s.equation(Q(X, X)); s.todo.append(('triple', z, T))

    def touch(s, w, a, b):
        if w in s.X or w not in s.W or {a, b} != set(w) or not {a, b} <= set(s.H): raise Bad('touch')
        a, b = s.H[a], s.H[b]; u = comb((QD(a, b), a), (-QD(a, a), b)); s.X[w] = prim([-dot(u, r) for r in ADJ]); s.equation(QD(a, a) * QD(b, b) - QD(a, b) ** 2); s.todo.append(('touch', w, [a, b]))

    def test(s, pos, more=()):
        """is everything that was assumed true at the sample pos;  more: polynomials that have to be different from 0"""
        G, q = pos; no = lambda x: Bad(f'the sample does not fit: {x}')
        if not degen.free(pos, s.Z, s.W)[0]: raise no('free')
        X = {z: degen.cross(*(G[c] for c in z)) for z in s.Z} | {w: degen.double(q, degen.line(G, w)) for w in s.W}; B = [X[z] for z in s.base]; v = [0] * len(VAR)
        if degen.rank(B) < 4 or any(limit.value(q, x, x) % Pr for x in X.values()): raise no('basis')
        for (i, j), n in QI.items(): v[n] = -limit.value(q, B[i], B[j]) % Pr
        I = nmod_mat([[x % Pr for x in b] for b in B], Pr).inv(); X = {z: [int(t) for t in (nmod_mat([[y % Pr for y in x]], Pr) * I).entries()] for z, x in X.items()}; H = {c: [sum(x * y for x, y in zip(G[c], b)) % Pr for b in B] for c in range(6)}; ev = lambda x: [at(p, v) for p in x]
        for t in s.todo:
            if t[0] == 'circle':
                _, c, R, F, B, x = t
                if degen.rank([ev(r) for r in R]) < len(R): raise no(t[:2])
                for i, f, b in zip(x, F, B):
                    y = at(b[f], v)
                    if not y or any(b[g] != 0 for g in F if g != f): raise no(t[:2])
                    v[i] = H[c][f] * pow(y, -1, Pr) % Pr
                if not (multiple(ev(s.H[c]), H[c]) and (not x or ev(s.H[c]) == H[c])): raise no(t[:2])
            elif t[0] in ('triple', 'touch'):
                if degen.rank([ev(x) for x in t[2]]) < len(t[2]) or not multiple(ev(s.X[t[1]]), X[t[1]]): raise no(t[:2])
            else:
                z, P = t[1], ev(t[2])
                if t[0] == 'point':
                    a, b = ev(t[3]), ev(t[4]); K = degen.null([list(r) for r in zip(P, a, b, X[z])], 4)
                    if degen.rank([P, a, b]) < 3 or len(K) != 1 or not K[0][3]: raise no(t[:2])
                    v[t[5]], v[t[6]] = K[0][1], K[0][2]
                elif degen.rank([P, ev(t[3])]) < 2: raise no(t[:2])
                if not multiple(ev(s.X[z]), X[z]): raise no(t[:2])
        if not all(v[:s.n]): raise no('a parameter is 0')
        if s.f is not None and (at(s.f, v) or not at(s.rest, v)): raise no('equation')
        for p in more:
            if not at(p, v): raise no('a fact')


# ---------------------------------------------------------------- the facts

O = [f'o{i}' for i in range(6)]; COM, KEY = "o'", 'o'


def facts(A, key, Z, W, ch):
    """{name: (polynomial, unknown signs, sign)}"""
    T = degen.special(A, Z, W)
    if T is None: raise Bad('faces with a common vertex')
    H = ch.H; Z = {z: (m, T[z, m]) for z, m in Z}; W = {w: (m, T[w, m]) for w, m in W}; X = {t: cof([H[c] for c in t]) for t in TRI}; sides = {m for m, _ in A.faces()}; out = {'det': (DET, [], -1)}; P = ch.X
    for i, j in QI: out['q', i, j] = q_(i, j), [], 1
    n = {z: I1 if z in ch.base else -Q(P[z], UNIT[0]) for z in P}
    for q in V.SUB: out['minor', q] = dot(H[q[0]], cof([H[r] for r in q[1:]])), [O[c] for c in q] + [KEY], 1 if key[V.POS[q]] == '+' else -1
    causal, fut, k = fivept.causal(A, key, list(Z), Z)
    if k: out['k'] = I1, [KEY, COM], -k
    pts = {z: (P[z], n[z], {d: m[d] for d in range(6) if d not in z}, {c: i + .5 for c, i, _ in F}) for z, (m, F) in (Z | W).items()}      # name: vector, sign, sides, places on the circles
    for z in Z:
        for x, y in itertools.combinations(z, 2):
            if sum({x, y} <= set(q) for q in Z) > 1: continue
            own = {A.G[c][(i + s) % len(A.G[c])][0] for c, i, _ in Z[z][1] for s in (0, 1)}; w, = [v for v, o, _ in A.G[x] if o == y and v not in own]
            Y = next(Y for Y in (cof([H[x], H[y], e]) for e in UNIT) if not ch.zero(Q(P[z], Y))); q = prim(second(P[z], prim(Y))); assert ch.zero(Q(q, q)) and ch.zero(dot(H[x], q)) and ch.zero(dot(H[y], q)); j = A.at[w, x]
            pts['second', x, y] = q, n[z] * -Q(q, P[z]), {d: A.side(x, j, d) for d in range(6) if d not in (x, y)}, {x: j, y: A.at[w, y]}
    for p, (v, f, m, _) in pts.items():
        for d, s in m.items(): out['side', p, d] = dot(H[d], v) * f, [O[d]], -1 if s else 1
    for (t, u), s in causal.items(): out['causal', t, u] = Q(X[t], X[u]), [O[c] for c in t + u], s
    for t, s in fut.items():
        for i, z in enumerate(ch.base):
            if z != t and not (len(z) == 2 and set(z) <= set(t)): out['future', t, i] = -Q(X[t], UNIT[i]), [O[c] for c in t] + [COM], s      # Q(T_w, Y) = 0 on L_w
    for t in TRI:
        if t not in Z: out['ball', t] = Q(X[t], X[t]), [], -1 if len({tuple(m[c] for c in t) for m in sides}) == 8 else 1
    for x, y in PAIRS:
        if (x, y) not in W: out['pair', x, y] = QD(H[x], H[x]) * QD(H[y], H[y]) - QD(H[x], H[y]) ** 2, [], 1 if A.cross(x, y) else -1
        S = {(m[x], m[y]) for m in sides}; S = {(0, 0), (0, 1), (1, 0), (1, 1)} - S if not A.cross(x, y) else {(W[x, y][0][x], W[x, y][0][y])} if (x, y) in W else ()
        if S: (a, b), = S; out['inner', x, y] = QD(H[x], H[y]), [O[x], O[y]], -1 if a == b else 1
    for c in range(6):
        out['real', c] = QD(H[c], H[c]), [], 1; L = sorted((at[c], p) for p, (_, _, _, at) in pts.items() if c in at); assert len({i for i, _ in L}) == len(L); w = next(i for i in range(4) if not ch.zero(H[c][i]))
        for a, b, d in itertools.combinations([p for _, p in L], 3): N = cof([pts[p][0] for p in (a, b, d)]); assert all(ch.zero(N[w] * x - H[c][w] * y) for x, y in zip(H[c], N)); out['order', c, a, b, d] = N[w] * H[c][w] * pts[a][1] * pts[b][1] * pts[d][1], [O[c], COM], -1
    out = ch.solved(out)
    if any(f[0] == 0 for f in out.values()): raise Bad('a fact is always 0')
    return out


# ---------------------------------------------------------------- the cases

class Signs:
    """linear equations over GF(2):  row (mask, bit): the product of the signs in the mask is -1 if the bit is 1;  every row is solved for its highest sign"""
    def __init__(s, R=()): s.R = dict(R)
    def reduce(s, m, b):
        for p, (r, c) in s.R.items():
            if m >> p & 1: m ^= r; b ^= c
        return m, b
    def add(s, m, sign):
        """False: a contradiction"""
        m, b = s.reduce(m, sign < 0)
        if not m: return not b
        p = m.bit_length() - 1
        for q, (r, c) in s.R.items():
            if r >> p & 1: s.R[q] = r ^ m, c ^ b
        s.R[p] = m, b; return True
    def value(s, i): m, b = s.reduce(1 << i, 0); return 0 if m else -1 if b else 1


def cases(F, gauge):
    """[(name, [polynomials > 0 in positive variables])], the irreducible polynomials (also those that occur only with even exponents)"""
    no = {x: i for i, x in enumerate([*O, COM, KEY] + VAR[6:])}; free = 8; fac = []; even = {}; L = Signs(); E = []
    for f, un, s in F.values():
        c, R = f.factor(); m = 0; t = C.constant(c)
        for p, e in R: t *= p ** int(e)
        assert t == f; even |= {str(p): p for p, e in R if e % 2 == 0}
        for x in [*un, *(p for p, e in R if e % 2)]:
            k = str(x)
            if k not in no:
                no[k] = len(no)
                if k in VAR: L.add(1 << no[k], 1)                                               # q_ij > 0
                else: fac.append((no[k], x))
            m ^= 1 << no[k]
        E.append((m, s if c > 0 else -s))
    test = [p for _, p in fac] + [p for k, p in even.items() if k not in no]
    if not all(L.add(*e) for e in E) or not all(L.add(1 << no[VAR[i]], 1) for i in gauge): return [], test
    used = sorted({i for _, p in fac for m in p.monoms() for i, e in enumerate(m) if e and i > 5}); odd = {i: sum(any(m[i] & 1 for m in p.monoms()) for _, p in fac) for i in used}; out = []

    def rec(L):
        while True:
            sg = [1] * 6 + [L.value(no[v]) for v in VAR[6:]]; new = False; left = []
            for k, p in fac:
                z = one(p, sg); y = L.value(k)
                if z and z == -y: return
                if z and not y: L.add(1 << k, z); new = True
                if not z: left.append((k, p, y))
            if not new: break
        un = [i for i in used if not sg[i]]; i = max(un, key=lambda i: odd[i], default=None)
        n = no[VAR[i]] if un else next((k for k in range(free) if not L.value(k)), None) if any(not y for _, _, y in left) else None      # a polynomial without a known sign: the unknown signs o make cases too
        if n is not None:
            for z in (1, -1):
                N = Signs(L.R)
                if N.add(1 << n, z): rec(N)
            return
        sub = [g * (s or 1) for g, s in zip(GEN, sg)]; pos = {k: p.compose(*sub, ctx=C) for k, p, _ in left}; rel = [r for r in L.R.values() if r[0] & r[0] - 1]
        if any(r[0] & (1 << free) - 1 for r in rel) and any(not y for _, _, y in left): raise Bad('cases')
        rel = [r for r in rel if not r[0] & (1 << free) - 1]
        if len(rel) > 6: raise Bad('too many relations')
        rows = [pos[k] * y for k, _, y in left if y]
        for n in range(1, len(rel) + 1):
            for R in itertools.combinations(rel, n):
                m = functools.reduce(lambda u, r: u ^ r[0], R, 0); assert not m & ~sum(1 << k for k in pos); rows.append(math.prod((pos[k] for k in pos if m >> k & 1), start=C.constant((-1) ** sum(r[1] for r in R))))
        out.append((''.join('0+-'[sg[i]] for i in used) + '/' + ''.join('0+-'[L.value(k)] for k in range(free)), rows))
    rec(L); return out, test


# ---------------------------------------------------------------- the lemmas

def load(n):
    with gzip.open(f'{DIR}/{n}.json.gz') as f: return json.load(f)


def state(d): A = V.read([d['map']])[d['map']]; Z, W = (frozenset((tuple(z), tuple(m)) for z, m in d[x]) for x in 'ZW'); return A, d['key'], Z, W


def lemma(d):
    """(the chart, the irreducible polynomials of the facts, the cases)"""
    S = state(d); ch = Chart(d, S[2], S[3]); return S, ch, *cases(facts(*S, ch), ch.gauge)[::-1]


@functools.lru_cache(None)
def proved(n):
    """(state, test) of the lemma n"""
    d = load(n); S, ch, fac, L = lemma(d)
    for name, rows in L:
        if name not in d['cases']: raise Bad(f'{n}: the case {name} is missing')
        try: posit.closed(VAR, [{tuple(map(int, m)): int(c) for m, c in p.to_dict().items()} for p in rows], d['cases'][name])
        except posit.Wrong as e: raise Bad(f'{n} {name}: {e}')
    return S, lambda pos: ch.test(pos, fac)


if __name__ == '__main__':
    import time
    for n in sys.argv[1:] or sorted(f[:-8] for f in os.listdir(DIR)): t = time.time(); proved(n); print('lemma', n, 'proved', len(load(n)['cases']), f'cases {time.time() - t:.1f}s', flush=True)
