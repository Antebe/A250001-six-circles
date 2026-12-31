"""fivept.py: five positions of six circles with five triple points that do not exist.  proved(id) checks the proof and returns the state for limit.py.

A state (A, key, Z) is explained in limit.py: a labelled arrangement, the signs of the 15 minors [a b c d], five triangles of A (circles:sides) that are shrunk to the points X_z.  A position that realizes it is a sphere and six planes.

The chart.  One of the X_z goes to infinity: its three circles become lines.  No two of them are parallel (circles that meet in an X_z cross there, limit.py: no two touch), and they do not meet in one more point (the minors are not 0, so any three planes are independent).
O = the common point of two of the lines, the axes u and v;  points have the coordinates (u, v) along the axes, |(u, v)|^2 = u^2 + v^2 + 2 c u v, c = the cosine of the angle between the axes, c^2 < 1.  A circle is a vector H = (H0, H1, H2, H3): H0 + H1 u + H2 v + H3 |.|^2 = 0.
The points X_z on an axis are (x, 0) or (0, x) with x != 0 if O is another X_z or not on all circles of z;  the direction of the axes is chosen such that a, b > 0.  Every circle is given by three linear conditions, see CHART:
points through which it goes (I = infinity, O, U(x) = (x, 0), W(x) = (0, x), N = (a, b g) / (1 + g) on the line through U(a) and W(b)), its power at O (pw), or its coefficient at u or v (cu, cv), both for H3 = 1:  a circle not in z does not go through X_z = I (a minor would be 0).
The conditions are independent, because the points are different.  So every position is given by a, b > 0 and the real numbers c, A, B, g, h, k.  CHART says which of them are not 0:
  U(x), W(x) with x = 0 would be O, a point of both axes;  every one of these points is a point of two circles beside the axis, so four circles would go through O.  g = 0 is N = U(a), 1/g = 0 is N = W(b):  four circles again.
  pw(x) with x = 0 is a circle through O:  if O is an X_z these are four circles through one point, if not they are the axes and one more circle, a triple t not in Z, but its X_t is not on the sphere (this is a fact, 'ball').
General position.  All facts are strict inequalities between polynomials, so the positions form an open set of (a, .., k):  if there is one, there is also one where finitely many given polynomials (none of them constant 0) are not 0.  The proofs use this to leave out cases like k = 0.
Facts.  h_i = o_i H_i with unknown signs o_i (h_i < 0 on the disk of i, keyverify.py).  A gives with X_t = the common point of the planes t (cofactors), Q = the form of the sphere, Q* = the dual form:
  minor   the sign of [a b c d] is the one of the key, up to a common sign o
  side    X_z, z in Z, is on the side of the circle d not in z which the triangle has
  second  two circles x, y of z in Z, not in two such z, cross once more: at the crossing of A which is no vertex of the triangle z.  It has the sides of this crossing.  Its vector: P = Q(Y, Y) X_z - 2 Q(X_z, Y) Y for any other point Y of the line of x and y.
          The number at 1 has the same sign in P and X_z (if X_z is I: the number at |.|^2 of X_z), because Q(X_z, P) = -2 Q(X_z, Y)^2 < 0, and Q(X, X') = -(the numbers at 1) (distance)^2 / 2 for points of the sphere
  causal  the signs of Q(X, Y) for many pairs of triple points, see `causal`
  ball    X_t, t not in Z, is inside of the sphere if the disks of t have all 8 sets of sides, and outside if not.  (Inside: all 8 orthants at X_t meet the sphere.  Outside: the ball is in a half space l > 0 at X_t, l = sum l_i h_i, and does not meet the orthant with the signs -l_i.)
          The sets of sides are the same with and without the small triangles z != t: at one of their edges the set changes only for a circle not in t.
  pair    x, y cross or do not cross: Q*(x, x) Q*(y, y) - Q*(x, y)^2 > 0 or < 0
  real    Q*(x, x) > 0;   angle  1 - c^2 > 0
Every fact is a polynomial with a sign.  `cases` goes through all signs of the variables and all o_i, o, and keeps those without a contradiction between the factors whose sign is known because all their terms have the same one.
Proofs.  In every case the variables are replaced by positive ones, and a system of inequalities between polynomials remains.  A certificate is a sum of products (m > 0) * (a monomial) * (some of the rows) without a positive coefficient: this is a contradiction."""
import sys, os, json, gzip, itertools, functools
from flint import fmpz_mpoly_ctx, Ordering
import keyverify as V, limit

DIR = os.environ.get('LEMMADIR', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'proofs', 'keyflow', 'fivept'))
# map: key, the faces: circles:sides
STATES = {98346: ('+++--+--++++-++', '012:110000 023:111000 135:111000 145:111000 345:111111'), 279344: ('+++---+--++++++', '012:110000 024:111000 045:111010 123:110100 135:111101'),
          305384: ('+++---+--+-++-+', '012:110000 024:111000 035:011110 134:110100 234:101100'), 233621: ('++++--+---+++++', '012:110000 034:011110 135:101100 234:111100 245:101110'),
          107525: ('+++++-++---++++', '012:110000 034:111000 124:111000 145:101110 235:111110')}


class Bad(Exception): pass


def state(i): k, Z = STATES[i]; return V.read([i])[i], k, frozenset((tuple(map(int, z.split(':')[0])), tuple(map(int, z.split(':')[1]))) for z in Z.split())


# ---------------------------------------------------------------- the chart

VAR = ('a', 'b', 'c', 'A', 'B', 'g', 'h', 'k'); C = fmpz_mpoly_ctx.get(VAR, Ordering.degrevlex); GEN = dict(zip(VAR, C.gens())); a, b, c, A, B, g, h, k = C.gens(); I1, O1 = C.constant(1), C.constant(0)
INF, ORI = (O1, O1, O1, I1), (I1, O1, O1, O1)
def U(x): return I1, x, O1, x * x
def W(x): return I1, O1, x, x * x
def pw(x): return I1, O1, O1, -x
def cu(x): return O1, I1, O1, -x
def cv(x): return O1, O1, I1, -x
NN = ((1 + g) * (1 + g), a * (1 + g), b * g * (1 + g), a * a + b * b * g * g + 2 * c * a * b * g)
# id: the three conditions for every circle, the variables that are not 0
CHART = {98346: ({1: (INF, ORI, U(a)), 3: (INF, ORI, W(b)), 5: (INF, U(A), W(B)), 0: (U(a), W(b), pw(g)), 2: (U(a), W(b), pw(h)), 4: (U(A), W(B), pw(k))}, 'ABghk'),
         279344: ({0: (INF, ORI, U(a)), 1: (INF, ORI, W(b)), 2: (INF, U(a), W(b)), 3: (W(b), W(B), cu(g)), 4: (U(a), U(A), cv(h)), 5: (U(A), W(B), pw(k))}, 'ABk'),
         305384: ({0: (INF, ORI, U(a)), 4: (INF, ORI, W(b)), 2: (INF, U(a), W(B)), 3: (U(A), W(b), W(B)), 1: (U(a), W(b), pw(g)), 5: (U(A), pw(h), cv(k))}, 'ABgh'),
         233621: ({2: (INF, ORI, U(a)), 4: (INF, ORI, W(b)), 5: (INF, U(a), W(b)), 0: (U(A), W(B), pw(k)), 1: (U(A), NN, pw(h)), 3: (ORI, W(B), NN)}, 'ABghk'),
         107525: ({4: (INF, ORI, U(a)), 1: (INF, ORI, W(b)), 5: (INF, U(a), W(b)), 0: (U(A), W(B), pw(k)), 3: (U(A), NN, pw(h)), 2: (ORI, W(B), NN)}, 'ABghk')}


def det3(m): return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
def cof(m): return [(-1) ** l * det3([[r[j] for j in range(4) if j != l] for r in m]) for l in range(4)]
def Q(x, y): return 2 * (x[1] * y[1] + x[2] * y[2]) + 2 * c * (x[1] * y[2] + x[2] * y[1]) - x[3] * y[0] - x[0] * y[3]                                        # 2 Q
def QD(x, y): return x[1] * y[1] + x[2] * y[2] - c * (x[1] * y[2] + x[2] * y[1]) - 2 * (1 - c * c) * (x[0] * y[3] + x[3] * y[0])
def dot(x, y): return sum((p * q for p, q in zip(x, y)), O1)


def circle(q):
    """the vector with the three conditions q, without a common factor"""
    H = cof(q); d = functools.reduce(lambda x, y: x.gcd(y), H); H = [x / d for x in H]; assert any(x != 0 for x in H) and all(dot(H, x) == 0 for x in q); return H


# ---------------------------------------------------------------- the facts

def causal(M, key, Z, T):
    """{(t, u): the sign of Q(X_t, X_u)}, t < u, for vectors h_i that are negative on the disks;  {t: the sign of o' X_t for the multiple of X_t in the future}, t not outside;  k, see below.
    Points of the sphere and of the inside have one multiple in the future: a convex cone, Q(F, F') < 0 for two of its vectors that are not on one ray of the sphere.
    Line.  The circle x (its disk on the left) goes into the disk of y at E and leaves it at L (vectors in the future).  X_xyd = o' m (d(E) L - d(L) E), m > 0, with one sign o' for all x, y, d:  X_xyd is on the line of x and y and d(X_xyd) = 0;
    the sign is the same for all positions of six oriented planes that can be moved into each other with x and y crossing, for d and x, y separately, and it does not change when x and y are exchanged (E and L, and the sign of the cofactors, too).
    So X_xyd is inside if d(E) d(L) < 0 (o' X_xyd has the sign of d(E) for its multiple in the future), it is E or L if d(E) or d(L) is 0 (d in z with x, y: the point is a point X_z), and it is outside if d(E) d(L) > 0.
    Order.  a > b if a = l b + f, l > 0, f != 0 in the closed future.  This is transitive, and -b > -a.  If a and b are outside or on the sphere, then Q(a, b) > 0:  0 <= Q(a, a) = l^2 Q(b, b) + 2 l Q(b, f) + Q(f, f), so 2 l Q(a, b) = 2 l^2 Q(b, b) + 2 l Q(b, f)
    >= l^2 Q(b, b) - Q(f, f) >= 0, and with 0 on the right b and f are on the sphere, so Q(a, b) = Q(f, b) < 0 or a, b are on one ray, but no two of the X_t are.
    On the line: Y_d = |d(L)| E - |d(E)| L is the multiple of X_xyd with the sign -o' d(E);  E > Y_d > -L;  Y_d > Y_e if |d(L)| |e(E)| > |d(E)| |e(L)|.
    e(X_xyd) = o' m (d(E) e(L) - d(L) e(E)) is the minor -[x y d e]: its sign is the one of the key, up to one common sign, and this is known from the d, e with d(E) d(L) <= 0 < e(E) e(L) (if there are none: k = 0, these comparisons are not used)"""
    zero = {}; fut = {}; rel = set(); com = set(); todo = []
    for z, (_, F) in T.items():
        for c, i, _ in F:
            for j in (i, i + 1): v, o, _ = M.G[c][j % len(M.G[c])]; zero[v] = (set(z) - {c, o}).pop()
    def put(d, k, v): assert d.setdefault(k, v) == v
    def minor(q): return parity(q) * (1 if key[V.POS[tuple(sorted(q))]] == '+' else -1)
    for x, y in limit.PAIRS:
        if not M.cross(x, y): continue
        E, L = [next(j for j, (_, o, e) in enumerate(M.G[x]) if o == y and e == f) for f in (1, 0)]; R = [d for d in range(6) if d not in (x, y)]; P = {}; out = []
        for d in R:
            p, q = P[d] = [0 if zero.get(M.G[x][j][0]) == d else -1 if M.side(x, j, d) else 1 for j in (E, L)]; assert p or q; t = tuple(sorted((x, y, d))); s = parity((x, y, d))
            if p * q <= 0: put(fut, t, s * (p or -q))
            if p * q > 0: out.append((d, t, -p * s))
            if not p * q: assert t in Z; out.append((d, t, None))
        for d, e in itertools.permutations(R, 2):
            (p, q), (u, v) = P[d], P[e]; w = {n for n in (p * v, -q * u) if n}
            if len(w) == 1: com.add(w.pop() * minor((x, y, d, e)))
        todo.append((x, y, P, out))
    if len(com) > 1: raise limit.Bad('the signs of the minors')
    k = com.pop() if com else 0                                                               # 0: the sign is not known
    for x, y, P, out in todo:
        for (d, t, a), (e, u, b) in itertools.permutations(out, 2):
            if a is None and b is None: a, b, ok = fut[t], -fut[u], True
            elif a is None: a = fut[t] if not P[d][0] else -fut[t]; ok = a == fut[t]                   # d(E) = 0: E > Y_e;  d(L) = 0: Y_e > -L
            elif b is None: b = fut[u] if not P[e][0] else -fut[u]; ok = b == -fut[u]
            else: ok = P[d][0] * P[e][0] * k * minor((x, y, d, e)) < 0
            if ok: rel |= {(t, a, u, b), (u, -b, t, -a)}
    while True:
        new = {(t, a, w, c) for t, a, u, b in rel for v, b2, w, c in rel if (v, b2) == (u, b)} - rel; rel |= new
        if not new: break
    assert all(t != u for t, _, u, _ in rel); Q = {}
    for t, u in itertools.combinations(sorted(fut), 2): Q[t, u] = -fut[t] * fut[u]
    for t, a, u, b in rel:
        if t < u: put(Q, (t, u), a * b)
    return Q, fut, k


def parity(t): return (-1) ** sum(x > y for x, y in itertools.combinations(t, 2))


def facts(i):
    """{name: (polynomial, circles whose o_i counts, does o count?, sign)}"""
    M, key, Z = state(i); H = {x: circle(q) for x, q in CHART[i][0].items()}; T = {z: (m, F) for (z, m), F in limit.triangles(M, Z).items()}; Z = [z for z, _ in Z]; assert len(T) == len(Z) == 5
    X = {t: cof([H[x] for x in t]) for t in limit.TRI}; sides = {m for m, _ in M.faces()}; out = {'angle': (1 - c * c, (), False, 1)}
    inf = [z for z in Z if all(x == 0 for x in X[z][:3])]; assert len(inf) == 1 and all(any(x != 0 for x in y) for y in X.values())
    for q in V.SUB: out['minor', q] = dot(H[q[0]], cof([H[r] for r in q[1:]])), q, True, 1 if key[V.POS[q]] == '+' else -1
    for z in Z:
        m, F = T[z]; assert Q(X[z], X[z]) == 0; n = X[z][3 if z == inf[0] else 0]
        for d in set(range(6)) - set(z): out['side', z, d] = dot(H[d], X[z]) * n, (d,), False, -1 if m[d] else 1
        for x, y in itertools.combinations(z, 2):
            if sum({x, y} <= set(q) for q in Z) > 1: continue
            own = {M.G[e[0]][(e[1] + s) % len(M.G[e[0]])][0] for e in F for s in (0, 1)}; w, = [v for v, o, _ in M.G[x] if o == y and v not in own]; j = M.at[w, x]
            Y = next(X[tuple(sorted((x, y, d)))] for d in range(6) if d not in z); q = [Q(Y, Y) * u - 2 * Q(X[z], Y) * v for u, v in zip(X[z], Y)]; assert Q(q, q) == 0 and dot(H[x], q) == 0 == dot(H[y], q)
            for d in set(range(6)) - {x, y}: out['second', x, y, d] = dot(H[d], q) * n, (d,), False, -1 if M.side(x, j, d) else 1
    for (t, u), s in causal(M, key, Z, T)[0].items(): out['causal', t, u] = Q(X[t], X[u]), t + u, False, s
    for t in X:
        if t not in Z: out['ball', t] = Q(X[t], X[t]), (), False, -1 if len({tuple(m[x] for x in t) for m in sides}) == 8 else 1
    for x, y in limit.PAIRS: out['pair', x, y] = QD(H[x], H[x]) * QD(H[y], H[y]) - QD(H[x], H[y]) ** 2, (), False, 1 if M.cross(x, y) else -1
    for x in range(6): out['real', x] = QD(H[x], H[x]), (), False, 1
    assert all(f[0] != 0 for f in out.values()); return out


def one(f, sg=None):
    """the sign of a polynomial whose terms have all the same sign, 0 if not;  sg: the signs of the variables (0: not known), positive without it"""
    s = 0
    for m, v in f.to_dict().items():
        z = 1 if v > 0 else -1
        for e, t in zip(m, sg or ()):
            if e & 1: z *= t
        if z == 0 or z == -s: return 0
        s = z
    return s


def cases(F, free):
    """[(signs of the variables, {name: polynomial > 0})] for all signs without a contradiction.  Facts with only one factor of unknown sign are used to simplify the others;  the name is one of the facts used.
    For the same signs of the variables several choices of the o_i and o can be left;  then only the facts are kept that all of these choices have"""
    L = []; out = {}
    for n, (f, cs, com, s) in F.items(): u, r = f.factor(); L.append((n, s if u > 0 else -s, [x for x, e in r if e % 2], cs, com))
    odd = {str(x): x for _, _, r, _, _ in L for x in r}
    for sv in itertools.product((1, -1), repeat=len(free)):
        sg = [1 if v in 'ab' else dict(zip(free, sv)).get(v, 0) for v in VAR]; known = {n: one(x, sg) for n, x in odd.items()}; M = []
        for n, s, r, cs, com in L:
            for x in r: s *= known[str(x)] or 1
            M.append((n, s, frozenset(str(x) for x in r if not known[str(x)]), cs + (6,) * com))
        for o in itertools.product((1, -1), repeat=7):
            need = {}; ok = True
            for n, s, q, cs in M:
                for x in cs: s *= o[x]
                if (s if not q else need.setdefault(q, (s, n))[0] * s) < 0: ok = False; break
            while ok:
                single = {x: s for q, (s, _) in need.items() if len(q) == 1 for x in q}; new = {}
                for q, (s, n) in need.items():
                    if len(q) > 1:
                        for x in q & set(single): s *= single[x]
                        q = q - set(single)
                    if (s if not q else new.setdefault(q, (s, n))[0] * s) < 0: ok = False
                if new == need: break
                need = new
            if ok: R = {n: functools.reduce(lambda u, x: u * odd[x], sorted(q), I1 * s) for q, (s, n) in need.items()}; out[tuple(sg)] = {n: x for n, x in out.get(tuple(sg), R).items() if R.get(n) == x}
    return [(dict(zip(VAR, sg)), R) for sg, R in out.items()]


# ---------------------------------------------------------------- rational functions of positive variables

class Rat:
    """n / d"""
    __slots__ = ('n', 'd')
    def __init__(s, n, d): s.n, s.d = n, d
    def of(s, o): return o if isinstance(o, Rat) else Rat(s.d * 0 + o, s.d * 0 + 1)
    def __add__(s, o): o = s.of(o); return Rat(s.n + o.n, s.d) if s.d == o.d else Rat(s.n * o.d + o.n * s.d, s.d * o.d)
    __radd__ = __add__
    def __neg__(s): return Rat(-s.n, s.d)
    def __sub__(s, o): return s + -s.of(o)
    def __rsub__(s, o): return s.of(o) - s
    def __mul__(s, o): o = s.of(o); return Rat(s.n * o.n, s.d * o.d)
    __rmul__ = __mul__
    def __truediv__(s, o): o = s.of(o); assert o.n != 0; return Rat(s.n * o.d, s.d * o.n)
    def __pow__(s, e): return Rat(s.n ** e, s.d ** e)
    def __eq__(s, o): o = s.of(o); return s.n * o.d == o.n * s.d


def ring(names): R = fmpz_mpoly_ctx.get(names.split(), Ordering.degrevlex); return [Rat(x, R.constant(1)) for x in R.gens()]


PRE = fmpz_mpoly_ctx.get([v + d for d in ('', '_') for v in VAR], Ordering.degrevlex)
def at(p, sub):
    """the polynomial p (in VAR) at the rational functions sub"""
    L = p.to_dict(); deg = [max(m[i] for m in L) for i in range(len(VAR))]; x = [sub[v] for v in VAR]; q = PRE.from_dict({m + tuple(n - e for n, e in zip(deg, m)): v for m, v in L.items()})
    return Rat(q.compose(*[y.n for y in x], *[y.d for y in x], ctx=x[0].n.context()), functools.reduce(lambda u, i: u * x[i].d ** deg[i], range(len(VAR)), x[0].d * 0 + 1))


def core(r, plus=()):
    """a polynomial with the sign of r: without squares and without the factors whose terms have all the same sign;  plus: polynomials that are known to be > 0"""
    s = 1; p = r.n * 0 + 1
    for f, w in ((r.n, 1), (r.d, 0)):
        u, L = f.factor(); s *= 1 if u > 0 else -1
        for x, e in L:
            if e % 2:
                if one(x): s *= one(x)
                elif -x in plus: s = -s
                elif x not in plus: p = p * x
    return p * s


def positive(r, plus=()): return core(r, plus) == 1


def agree(p, q, plus=()):
    """p and q have the same sign for all positive values of the variables (where the polynomials plus are > 0)"""
    x, y = p.n * q.d, p.d * q.n; assert x != 0 and y != 0; z = x.gcd(y); return positive(Rat(x / z, y / z), plus)


class Case:
    """the facts {name: polynomial > 0} in one case, with positive variables"""
    def __init__(s, sg, F): s.sg, s.F, s.plus = sg, F, ()
    def put(s, **sub):
        for v, x in sub.items():
            if s.sg[v] and not positive(x * s.sg[v]): raise Bad(f'sign of {v}')
        s.sub = sub
    def raw(s, **rows):
        """the row, a polynomial in VAR, is a fact"""
        for r, (n, x) in rows.items():
            if s.F.get(n) != x: raise Bad(f'{r} is not {n}')
    def check(s, **rows):
        """the row is > 0 because of the fact (and the rows before)"""
        for r, (n, x) in rows.items():
            if n not in s.F or not agree(at(s.F[n], s.sub), x, s.plus): raise Bad(f'{r} is not {n}')
            s.plus += core(x),


def certificate(name, rows, loose=()):
    """the rows are > 0 (the ones in loose >= 0): a contradiction by the file DIR/name"""
    if any(e % 2 == 0 and not one(x) for n in loose for x, e in rows[n].n.factor()[1]): raise Bad(f'{name}: a square in a loose row')
    K = json.load(gzip.open(f'{DIR}/{name}.json.gz'))
    if not K['terms'] or any(n not in rows for t in K['terms'] for n in t[0]): raise Bad(f'{name}: row')
    P = {n: core(rows[n]) for n in {n for t in K['terms'] for n in t[0]}}; N = next(iter(P.values())); by = {}; strict = False
    for ns, m, v in K['terms']:
        if not (isinstance(v, int) and v > 0 and len(m) == len(N.context().names()) and min(m) >= 0): raise Bad(f'{name}: term')
        D = by.setdefault(tuple(ns), {}); D[tuple(m)] = D.get(tuple(m), 0) + v; strict |= not set(ns) & set(loose)
    L = sum((functools.reduce(lambda u, n: u * P[n], ns, N.context().from_dict(D)) for ns, D in by.items()), N * 0).to_dict().values()
    if any(v > 0 for v in L) or not (strict or any(v < 0 for v in L)): raise Bad(f'{name}: no contradiction')


def triangle(a, b, d): return {'d<a+b': a + b - d, 'd>a-b': d - a + b, 'd>b-a': d + a - b}


def only(i):
    """the only case of the state i"""
    L = [Case(*x) for x in cases(facts(i), CHART[i][1])]
    if len(L) != 1: raise Bad(f'{i}: {len(L)} cases')
    return L[0]


# ---------------------------------------------------------------- the five proofs

def proof_233621():
    """All letters are positive: A, g, h are replaced by -A, -1 - G, -h;  d = |U(a) W(b)|, e = d / G = |W(b) N|, c = (a^2 + b^2 - d^2) / 2ab;  angle: (a + b - d)(d - a + b)(d + a - b) > 0, so all three are > 0 (the sum of two of them is).
    Rows: b > B, B^2 > k, A^2 > k, aA > h;  r21 = b(b - B) - e^2;  r60;  r62, linear in h;  cr: the circles 0 and 5 cross.
    p = (a + A)(a + k/A) and q = (b - B)(b - k/B) are the powers of U(a) and W(b) for the circle 0, s = sqrt q > f = b - B, because b - k/B > b - B.  cr = (d + s + sqrt p)(d - s - sqrt p)(d + s - sqrt p)(d - s + sqrt p) > 0: one of d, s, sqrt p is longer than the others together.
    s > d + sqrt p: no, s < b < a + d < sqrt p + d.
    I.   d > s + sqrt p: d > s, (d - s)^2 > p and r60 do not go together.  Variables: a = x + y, b = x + z, d = y + z, s = f + w, k = B (b - s^2 / f).
    II.  sqrt p > d + s: r62 > 0 at h = aA or at h = 0 (linear), the other rows do not contain h.
         h = aA: only p > (d + s)^2 > d^2 + f (b - k/B) + 2 d f is used.
         h = 0:  a, b, c, A, B, k stay, G is free.  r60 is concave in G > 0 and goes to -infinity for G -> infinity:  M = b^2 (1 + G) - a^2 + d^2 + d^2 / G is convex, and r60 = -2AB (Bb - k) M + (linear in G), with G the coefficient -2ABb (b - B)(Bb - k) < 0 in all.
         r62 = AB (A^2 - k) M + (linear in G) is convex.  So r62 is > 0 at one end of the interval {r21 >= 0, r60 >= 0}: (i) r21 = 0, or (ii) r60 = 0.
         Variables: f = v^2, b - k/B = t^2, t = v + q, s = vt.  (i) b = u^2, u = t + n, e = uv.  (ii) b = t^2 + j, and R1 = 2 (Bb - k) r62 + (A^2 - k) r60 > 0 with the coefficient c1 < 0 of G."""
    P = only(233621); L = ('causal', (0, 3, 5), (0, 4, 5))
    def r60(a, b, d, e, A, B, k): G = d / e; g = G + 1; C = a * a + b * b - d * d; return 2*A*A*B*B*a*b - A*A*B*a*k + 2*A*B**3*b*b*g - A*B*B*b*k*(2*G + 1) - A*b*k*k + 2*B*B*a*b*k - B*a*k*k + A*B*k*C - 2*A*B*(B*b - k)*M(a, b, d, G)
    def r62(a, b, d, e, A, B, k, h):
        G = d / e; g = G + 1; C = a * a + b * b - d * d
        return A*B*(A*A - k)*M(a, b, d, G) - (A**4*B*a + A**3*B*B*b*g + A**3*b*k*g - A*A*B*a*k + A*A*B*k*g*C/a) - h*(A**3*B*G - A*A*B*a + A*A*B*g*C/a + A*B*B*b*g - A*B*k*G + A*b*k*g + B*a*k)
    def M(a, b, d, G): return b*b*(G + 1) - a*a + d*d + d*d/G
    P.raw(g=(('minor', (0, 1, 2, 4)), -1 - GEN['g']), angle=('angle', 1 - GEN['c']**2))
    a, b, d, e, A, B, k, h = ring('a b d e A B k h'); P.put(a=a, b=b, c=(a*a + b*b - d*d) / (2*a*b), A=-A, B=B, g=-1 - d/e, h=-h, k=k); p = (a + A) * (a + k/A); q = (b - B) * (b - k/B); T = triangle(a, b, d); P.plus = tuple(core(x) for x in T.values())
    P.check(b=(('side', (0, 3, 4), 5), b - B), k=(('second', 0, 4, 3), B*B - k), A=(('second', 0, 2, 1), A*A - k), h=(('second', 1, 2, 5), a*A - h), r21=(('second', 3, 5, 1), b*(b - B) - e*e),
            r60=(L, r60(a, b, d, e, A, B, k)), r62=(('second', 0, 1, 2), r62(a, b, d, e, A, B, k, h)), cr=(('pair', 0, 5), (d*d - p - q)**2 - 4*p*q))
    x, y, z, e, A, f, w = ring('x y z e A f w'); a, b, d, s = x + y, x + z, y + z, f + w; B = b - f; k = B*(b - s*s/f); certificate('233621_I', {'60': r60(a, b, d, e, A, B, k), 'cr': (d - s)**2 - (a + A)*(a + k/A), 'd>s': d - s})
    x, y, z, e, A, B, k = ring('x y z e A B k'); a, b, d = x + y, x + z, y + z; f = b - B
    certificate('233621_II_h', {'b>B': f, 'k<B2': B*B - k, 'A2>k': A*A - k, '21': b*f - e*e, '60': r60(a, b, d, e, A, B, k), '62': r62(a, b, d, e, A, B, k, a*A), 'cr1': (a + A)*(a + k/A) - d*d - f*(b - k/B) - 2*d*f})
    v, q, n, a, A, d = ring('v q n a A d'); t = v + q; u = t + n; b = u*u; e = u*v; B = b - v*v; k = B*(b - t*t); certificate('233621_II_i', {'62': r62(a, b, d, e, A, B, k, a*0), 'A2>k': A*A - k, 'cr': (a + A)*(a + k/A) - (d + v*t)**2, **triangle(a, b, d)})
    v, q, j, a, A, d, e = ring('v q j a A d e'); t = v + q; b = t*t + j; B = b - v*v; k = B*j; R1 = lambda e: 2*(B*b - k)*r62(a, b, d, e, A, B, k, a*0) + (A*A - k)*r60(a, b, d, e, A, B, k); c1 = R1(d/2) - R1(d); r = r60(a, b, d, e, A, B, k)
    if not R1(d/3) - R1(d/2) == c1: raise Bad('R1 is not linear in G')
    if not c1 == -2*A*b*k*(B*b - k)*(A*A + B*B + A*B*(a*a + b*b - d*d)/(a*b)): raise Bad('c1')
    certificate('233621_II_ii', {'21': b*v*v - e*e, '60': r, '-60': -r, '62': r62(a, b, d, e, A, B, k, a*0), 'A2>k': A*A - k, 'R1': R1(e), '-c1': -c1, 'cr': (a + A)*(a + k/A) - (d + v*t)**2, **triangle(a, b, d)}, ('21', '60', '-60'))


def same(**L):
    """identities"""
    for n, (x, y) in L.items():
        if not x == y: raise Bad(f'identity {n}')


def proof_107525():
    """All letters are positive: A, B, g, h are replaced by -A, -B, -1 - G, -h;  K = k / A, L = k / B, d = |U(a) W(b)|, e = d / G, c = (a^2 + b^2 - d^2) / 2ab.
    q = the circle 0, q(x) = the power of the point x.  Points: U = (a, 0), V = (0, b), P = (-A, 0), P' = (-K, 0), R = (0, -B) and (0, -L);  q goes through the last four, k = AK = BL.  z = the circle 5, the line UV.  N = V + (V - U) / G = (-X, Y) on z beyond V, |VN| = e.
    Rows: A > K, B > L;  m: N is inside of the circle m through O, P', R:  KX > |N|^2 + BY;  r5: e^2 > b(b + B);  r6: A (A q(N) - K |NP|^2) + h (q(N) - |NP|^2) > 0;  cr: q and z cross.
    1. p1 = (a + A)(a + K), p2 = (b + B)(b + L) are the powers of U and V.  cr: one of d, sqrt p1, sqrt p2 is longer than the others together.  d < a + b < sqrt p1 + sqrt p2.
       m is a(a + K) > (1 + G)(f + d^2 / G), f = b(b + B) > b^2.  So a(a + K) > f + d^2 + 2d sqrt f > (b + d)^2 + bB > a^2 + bB, aK > bB.  sqrt p2 > d + sqrt p1 would give bL > aA + a(a + K) + d^2 - f > aA, so KL > AB, but K < A and L < B.
       So sqrt p1 > d + sqrt p2: both points of q on z are beyond V, seen from U.
    2. At a point (-x, y), y > 0, with t = K - x:  q - m = At + Ly (affine), m = |(t, y)|^2 - Kt + (B - 2Kc) y, q = |(t, y)|^2 + (A - K) t + (B + L - 2Kc) y.  L / A = K / B, and j = B - 2Kc + K^2 / B >= 0.
       q - m <= 0 gives m >= jy >= 0.  q - m > 0 gives q > jy >= 0.  So q - m > 0 at N, also at all points (0, y), and then on the segment from such a point to N:  q > 0 there.  The points of q on z are beyond N.  X1 = one of them.
    3. T(x) = q(x) - |xP|^2 is affine, T(U) = (a + A)(K - A) < 0, T(X1) <= 0, so T(N) < 0.  By r6  E = A q(N) - K |NP|^2 > 0.
    4. On the circle q the function l(x) = k |Nx|^2 - q(N) |x|^2 is affine (|x|^2 is).  l(P) = -AE < 0.  For the affine function l(O) = k (2 |N|^2 - (A + K) X + (B + L) Y) < 0 by m, A > K, B > L.
       V' = (0, b'), b <= b' <= Y:  |V'N|^2 - b'(b' + B) = |N|^2 - b' (2Y - 2cX + B) is > 0 at b (r5).  b' = its first zero, or Y if there is none before Y.
       N - V' = al (N - V) + be (P' - N) with al > 0, be >= 0, so the ray from N in this direction meets the disk of q between X1 and P'.  By 2. both points of q on the line V'N are beyond N, seen from V'.  Their distances from V' have the product (b' + B)(b' + L), so the sum is >= 2 sqrt of it.
       a. b' = Y, X^2 >= M^2 = Y(Y + B).  E is convex in X (A - K > 0), the row cr' = A + K + 2cY - 2 sqrt((Y + B)(Y + L)) >= 0 does not contain X, and m > 0 for X between two numbers with the product M^2.  So E > 0 at X = M or at the larger number, m = 0.  Certificates 107525_a (m = 0, X = M + r) and 107525_b (X = M).
       b. b' < Y, |V'N|^2 = b'(b' + B) = s^2, y' = Y - b' > 0.  X1' = a point of q on the line V'N, D = N - V' = (-X, y'), X1' = V' + rD, r > 1.
          l(R) >= 0:  F(x) = B q(x) - L |xR|^2 has F(0, y) = (B - L) y (y + B):  a circle for which V' has the power s^2.  F(X1') <= 0 and |V'X1'| > s, so N, at the distance s, is inside or on it: F(N) <= 0, and l(R) = -B F(N).
          D = X1' / r + (b' / rB) R is in the cone over the disk q with the apex O.  So the ray from O in the direction D meets q;  Pa = tD the point farther from O, Ka <= Aa the two distances, Aa Ka = k.
          With the axis along -D instead of u:  N = (-s, b'), and 107525_b with b', s, Aa, Ka instead of Y, M, A, K (there A > K, cr' only >= 0) gives E <= 0 for Pa:  l(Pa) >= 0.
          P = x Pa + y R with x = A / tX > 0, y = Ay' / XB > 0.  x + y >= 1, because P / (x + y) is in the disk of q and P is the farther point on its ray.  So l(P) = x l(Pa) + y l(R) - (x + y - 1) l(O) >= 0, against l(P) < 0.
    Certificates: Y = b, sqrt(Y(Y + L)) = n = b + p, M = n + q, so sqrt((Y + B)(Y + L)) = M n / b;  w = 2c."""
    P = only(107525); P.raw(g=(('minor', (0, 1, 2, 4)), -1 - GEN['g']), angle=('angle', 1 - GEN['c']**2))
    a, b, d, e, A, B, k, h = ring('a b d e A B k h'); G = d / e; c = (a*a + b*b - d*d) / (2*a*b); P.put(a=a, b=b, c=c, A=-A, B=-B, g=-1 - G, h=-h, k=k); P.plus = tuple(core(x) for x in triangle(a, b, d).values())
    K = k / A; L = k / B; X = a / G; Y = b*(G + 1) / G; N2 = X*X + Y*Y - 2*c*X*Y; qN = N2 - (A + K)*X + (B + L)*Y + k; NP = N2 - 2*A*X + 2*A*c*Y + A*A; p1 = (a + A)*(a + K); p2 = (b + B)*(b + L); f = b*(b + B)
    P.check(A=(('second', 0, 4, 3), A - K), B=(('second', 0, 1, 2), B - L), m=(('second', 0, 4, 2), K*X - N2 - B*Y), r5=(('second', 2, 5, 3), e*e - f), r6=(('second', 0, 3, 4), A*(A*qN - K*NP) + h*(qN - NP)), cr=(('pair', 0, 5), (d*d - p1 - p2)**2 - 4*p1*p2))
    same(e=(N2 - 2*b*(Y - c*X) + b*b, e*e), m=(G*(K*X - N2 - B*Y), a*(a + K) - (1 + G)*(f + d*d/G)))
    A, K, B, c, x, y, X, Y, b, r = ring('A K B c x y X Y b r'); k = A*K; L = k / B; t = K - x; n = lambda x, y: x*x + y*y + 2*c*x*y; q = lambda x, y: n(x, y) + (A + K)*x + (B + L)*y + k; m = lambda x, y: n(x, y) + K*x + B*y; j = B - 2*K*c + K*K/B; qN = q(-X, Y); E = A*qN - K*n(A - X, Y); den = b*X + K*(Y - b)
    same(qm=(q(-x, y) - m(-x, y), A*t + L*y), m2=(m(-x, y), n(t, y) + j*y - (A*t + L*y)*K/A), q2=(q(-x, y), n(t, y) + j*y + (A*t + L*y)*(A - K)/A), TU=(q(x, 0*x) - n(x + A, 0*x), (x + A)*(K - A)), lP=(k*n(A - X, Y) - qN*A*A, -A*E),
         l=(k*n(x + X, y - Y) - qN*n(x, y), k*(n(X, -Y) - k + qN) + 2*k*(x*X + y*(-Y) + c*(y*X - x*Y)) + (qN - k)*((A + K)*x + (B + L)*y) + (k - qN)*q(x, y)), lO=(n(X, -Y) - k + qN, 2*n(X, -Y) - (A + K)*X + (B + L)*Y),
         V=(n(X, b - Y) - b*(b + B), n(X, -Y) - b*(2*Y - 2*c*X + B)), D1=(-X*den, -X*(r*X + K*(Y - r)) + (r - b)*X*(X - K)), D2=((Y - r)*den, (Y - b)*(r*X + K*(Y - r)) - (r - b)*X*Y),
         F=(B*q(0*y, y) - L*n(0*y, y + B), (B - L)*y*(y + B)), lR=(k*n(X, -B - Y) - qN*B*B, -B*(B*qN - L*n(X, -B - Y))), cr=(q(-x, Y), x*x - (A + K + 2*c*Y)*x + (Y + B)*(Y + L)), E=(E, (A - K)*(n(X, -Y) - A*X) + A*(B + L - 2*c*K)*Y))
    def rows(b, p, q, K, w, X): n = b + p; M = n + q; B = (M*M - b*b) / b; L = (n*n - b*b) / b; A = B*L / K; return {'A>K': A - K, 'e': (A - K)*(X*X + b*b - w*X*b - A*X) + A*(B + L - w*K)*b, 'cr': A + K + w*b - 2*M*n/b, 'w<2': 2 - w, 'w>-2': 2 + w}
    b, p, q, r, K = ring('b p q r K'); M = b + p + q; X = M + r; w = (X*X + M*M - K*X) / (b*X); certificate('107525_a', rows(b, p, q, K, w, X), ('cr',))
    b, p, q, K, w = ring('b p q K w'); certificate('107525_b', rows(b, p, q, K, 2 - w, b + p + q), ('A>K', 'cr'))


def replace(p, x, n, d, *known):
    """d^deg p(x = n / d) for polynomials of one ring, without the factors known, which are > 0"""
    i = p.context().names().index(x); L = {}; r = p * 0
    for m, v in p.to_dict().items(): L.setdefault(m[i], {})[m[:i] + (0,) + m[i + 1:]] = v
    for j in range(max(L), -1, -1): r = r * n + p.context().from_dict(L.get(j, {})) * d ** (max(L) - j)
    for f in known:
        while True:
            q, z = divmod(r, f)
            if z != 0: break
            r = q
    return r


def proof_98346():
    """The variables A, B, g, h, k are positive.  With b as the unit of length: u = a^2, Q = aA, B, g, h, k and x = ca.  The circles 0, 2, 4 go through the points a, g/a | a, h/a | A, k/A of the axis 1 and b, g/b | b, h/b | B, k/B of the axis 3;  the circle 5 is the line U(A) W(B).
    Rows: Q > u, B > 1, k > Q, k < B^2, 1 < g < u, h < u.  r6 (the sum of two facts, c cancels): h (Q - uB) < z = B(Q - u) - uQ(B - 1).
    p24 = 4K^2 x^2 + 4X x + .. < 0, K = k - h: the circles 2 and 4 do not cross, so x is inside of the interval m +- w, m = -X / 2K^2, w^2 = Rr / (QBK^2)^2.
    p05 = (2QBx - Z)^2 - 4 Wn > 0: the circle 0 crosses the line 5, so x is outside of the interval M +- W, M = Z / 2QB, W^2 = Wn / (QB)^2.
    1. p05 is a convex function of g.  So it is > 0 for g = 1 or for g = u (with the same x).
    2. For these two g the first interval is in the second one: W^2 - w^2 - (m - M)^2 >= 0 and (W^2 - w^2 - (m - M)^2)^2 - 4 (m - M)^2 w^2 >= 0, then W >= w + |m - M|.  With Y = 2QBK^2 (m - M) these are En / (2QBK^2)^2 and F / (2QBK^2)^4,  En = 4K^4 Wn - 4Rr - Y^2,  F = En^2 - 16 Y^2 Rr.
       The region: Q <= uB would give 0 < z + h (uB - Q) <= z + u(uB - Q) = -B(Q - u)(u - 1).  So Q > uB, 0 < h < z / (Q - uB).  z = Q d0 - uB > 0, d0 = B - uB + u, so d0 > 0 and Q0 = uB / d0 < Q < k < B^2.  Q0 < B^2 is u (B^2 - B + 1) < B^2.
       So there are positive numbers t, s, b, e, q with  B = 1 + b,  V = B^2 - B + 1,  u = (1 + t B^2 / V) / (1 + t),  k = (Q0 + q B^2) / (1 + q),  Q = (Q0 + s k) / (1 + s),  h = e / (1 + e) * z / (Q - uB).  In these numbers En and F / K^4 have only positive coefficients (K > 0 because h < u < Q < k)."""
    P = only(98346); v = GEN; a, b, c, A, B, g, h, k = v.values()
    L1, L2 = [a*a*b*A - a*b*b*B - b*A*h + a*B*h + x for x in (2*a*b*A*B*c - 2*a*a*A*B, 2*b*b*A*B - 2*a*b*A*B*c)]
    P.raw(Q=(('side', (0, 1, 2), 5), A - a), B=(('side', (0, 2, 3), 5), B - b), k=(('minor', (0, 1, 2, 4)), k - a*A), k2=(('second', 3, 4, 5), B*B - k), g1=(('second', 0, 3, 2), g - b*b), g2=(('second', 0, 1, 2), a*a - g), h=(('second', 1, 2, 0), a*a - h), r61=(('causal', (0, 2, 5), (1, 2, 5)), L1), r62=(('causal', (0, 2, 5), (2, 3, 5)), L2))
    def p24(u, Q, B, h, k):
        s1, s2, r1, r2 = u + h, 1 + h, (Q*Q + k*u) / Q, (B*B + k) / B; X = 2*h*r1*r2 - (h + k)*(r1*s2 + r2*s1) + 2*k*s1*s2
        return X, -4*(h - k)**2*u - 4*h*(r1**2 + u*r2**2) + 4*(h + k)*(r1*s1 + u*r2*s2) - 4*k*(s1**2 + u*s2**2) + (r1*s2 - r2*s1)**2
    def p05(u, Q, B, g): return Q*Q + u*B*B - (Q - u)*(Q - g) - u*(B - 1)*(B - g), u*(Q - u)*(Q - g)*(B - 1)*(B - g)
    a, b, A, B, g, h, k, v = ring('a b A B g h k v'); P.put(a=a, b=b, c=1 - v, A=A, B=B, g=g, h=h, k=k); P.plus = core(2 - v),
    j = b*b; u, Q, x = a*a/j, a*A/j, (1 - v)*a/b; X, C = p24(u, Q, B/b, h/j, k/j); Z, Wn = p05(u, Q, B/b, g/j)
    same(r6=(at(L1 + L2, P.sub)*a/b**5, 2*(B/b*(Q - u) - u*Q*(B/b - 1) - h/j*(Q - u*B/b))))
    P.check(p24=(('pair', 2, 4), -4*((h - k)/j)**2*x*x - 4*X*x - C), p05=(('pair', 0, 5), (2*Q*B/b*x - Z)**2 - 4*Wn))
    u, Q, B, h, k, *y = ring('u Q B h k t s b e q'); X, C = p24(u, Q, B, h, k); K = k - h; Rr = (Q - u)*(k - Q)*(Q - h)*(k*u - h*Q)*(B - 1)*(k - B)*(B - h)*(k - h*B); z = B*(Q - u) - u*Q*(B - 1); dd = Q - u*B; d0 = B - u*B + u; V = B*B - B + 1; f = lambda g: (lambda Z, W: (Z - 2*Q*B*y[0])**2 - 4*W)(*p05(u, Q, B, g))
    same(w=(Q*Q*B*B*(X*X - K*K*C), 4*Rr), g=((f(0) + f(2) - 2*f(1)) / 2, (Q - u - u*(B - 1))**2), dd=(z - u*dd, -B*(Q - u)*(u - 1)), z=(z, Q*d0 - u*B))
    t, s, b, e, q = [y.n for y in y]; n = lambda r: (r + u*0).n; one = t*0 + 1; un, ud = n(V) + t*n(B*B), n(V)*(1 + t); d0k = n(k*d0 - u*B); pos = [n(x) for x in (dd, Q - u, u, Q, B - 1, B, k - Q)]; po1 = [n(x) for x in (d0, u, B, B - 1, u - 1)]
    for g in (u, u*0 + 1):
        Z, Wn = p05(u, Q, B, g); Y = -(Q*B*X + Z*K*K); same(Y=(Y / (2*Q*B*K*K), -X / (2*K*K) - Z / (2*Q*B))); En = 4*Wn*K**4 - 4*Rr - Y*Y
        for w in (En, En*En - 16*Y*Y*Rr):
            w, r = divmod(w.n, w.d)
            if r != 0: raise Bad('98346: denominator')
            w = replace(replace(w, 'h', n(h), one, n(K)), 'h', e*n(z), (1 + e)*n(dd), *pos); w = replace(w, 'Q', n(u*B) + s*n(k*d0), n(d0)*(1 + s), 1 + s, s, d0k, *po1); w = replace(w, 'k', n(u*B) + q*n(B*B*d0), n(d0)*(1 + q), 1 + q, q, *po1)
            w = replace(w, 'u', un, ud, 1 + t, t, n(V), n(B), n(B - 1), un); w = replace(w, 'B', b + 1, one, b)
            if w == 0 or min(w.coeffs()) < 0: raise Bad('98346: a negative coefficient')


def proof_279344():
    """The circle 2 is the line U(a) W(b);  4 goes through U(a), U(A), 3 through W(b), W(B), and 5 through U(A), U(k/A), W(B), W(k/B).  A, B, k > 0.
    B > b, k > aA.  -h > 2B and aA + B^2 + Bh > 0 give aA > B^2.  0 and 3 cross, both crossings on the axis of 0 are real: g^2 > 4bB.  g < 0 (l0).  With v = sqrt(bB): -g > 2v, and 2bB + ag > 0 gives a < v.
    c < 1.  c < c1 = (a^2 - aA + b (aA + B^2) / B) / 2ab:  a^2 - aA - bh - 2abc > 0 and -h < (aA + B^2) / B.
    c > c2 = ((B - b) B (A^2 + k) + 2Av (k - B^2)) / 2AB(k - bB):  the fact u is linear in g with the coefficient A(k - B^2) > 0, so it is still true for g = -2v.
    2 and 5 do not cross:  (c - M)^2 < W2,  U1 = (a - A)(a - k/A) and U2 = (b - B)(b - k/B) the powers of U(a) and W(b) for the circle 5, M = (a^2 + b^2 - U1 - U2) / 2ab, W2 = U1 U2 / a^2 b^2.
    So c2 < 1 and c2 < c1.  If c2 < M:  279344_a.  If c2 >= M:  (c2 - M)^2 < (c - M)^2 < W2, 279344_b.
    Variables: v, B = v + r, a = v^2 / (v + e), b = v^2 / B, aA = B^2 + p, k = aA + q."""
    P = only(279344); a, b, c, A, B, g, h, k = GEN.values()
    P.raw(B=(('side', (1, 3, 5), 2), B - b), k=(('minor', (0, 1, 4, 5)), k - a*A), h=(('causal', (1, 2, 4), (1, 3, 4)), -2*B - h), n=(('side', (1, 3, 5), 4), a*A + B*B + B*h), l0=(('causal', (0, 3, 4), (0, 3, 5)), -2*b*A*B - 2*a*k - g*(a*A + k)), l1=(('causal', (0, 1, 3), (0, 2, 3)), 2*b*B + a*g),
          g=(('pair', 0, 3), (1 - c*c)*(g*g - 4*b*B)), t=(('second', 2, 4, 0), a*a - a*A - b*h - 2*a*b*c), u=(('second', 3, 5, 1), 2*A*B*(k - b*B)*c - (B - b)*B*(A*A + k) + g*A*(k - B*B)))
    def M(a, b, A, B, k): U1 = (a - A)*(a - k/A); U2 = (b - B)*(b - k/B); return (a*a + b*b - U1 - U2) / (2*a*b), U1*U2 / (a*a*b*b)
    def c1(a, b, A, B): return (a*a - a*A + b*(a*A + B*B)/B) / (2*a*b)
    def c2(a, b, A, B, k, v): return ((B - b)*B*(A*A + k) + 2*A*v*(k - B*B)) / (2*A*B*(k - b*B))
    a, b, w, A, B, g, h, k, v = ring('a b w A B g h k v'); c = 1 - w; P.put(a=a, b=b, c=c, A=A, B=B, g=-g, h=-h, k=k); P.plus = core(2 - w),; m, W2 = M(a, b, A, B, k)
    P.check(x=(('pair', 2, 5), W2 - (c - m)**2))
    same(p=(a*A + B*B - B*h + B*(h - 2*B), a*A - B*B), c1=(a*a - a*A + b*h - 2*a*b*c, 2*a*b*(c1(a, b, A, B) - c) - b/B*(a*A + B*B - B*h)), c2=(2*A*B*(k - b*B)*c - (B - b)*B*(A*A + k) - 2*v*A*(k - B*B), 2*A*B*(k - b*B)*(c - c2(a, b, A, B, k, v))))
    v, r, e, p, q = ring('v r e p q'); B = v + r; a = v*v / (v + e); b = v*v / B; A = (B*B + p) / a; k = B*B + p + q; m, W2 = M(a, b, A, B, k); x = c2(a, b, A, B, k, v)
    certificate('279344_a', {'1-c2': 1 - x, 'M-c2': m - x}); certificate('279344_b', {'c1-c2': c1(a, b, A, B) - x, '1-c2': 1 - x, '-D': W2 - (x - m)**2})


@functools.cache
def proof_305384():
    """The circle 2 is the line U(a) W(B);  3 goes through U(A), W(b), W(B), 1 through U(a), U(g/a), W(b), W(g/b), and 5 through U(A), U(h/A) and has the power y^2 + ky + h at the points W(y).  A is replaced by -A < 0, X = bB.
    X > g > h, g > a^2, b > B, A^2 > X, so A > B and A^2 > h.  S = g s1 + s0 > 0, L = g l1 + l0 > 0, Z > 0 are the rows with g and k.
    1. k < 0:  k is replaced by -k.  k^2 > 4h, because 4 and 5 cross:  5 meets the axis W in two points y1 < y2, y1 y2 = h, y1 + y2 = k.  Bk < 2h gives B < 2h/k < y2, and B^2 - Bk + h = (B - y1)(B - y2) > 0, so B < y1;  b = X/B > h/y1 = y2.
       S has the coefficient -2aA(X - h)(X - g) of c, so S > 0 for c = -1:  S = a (S0 + sA t1), Z = a (Z0 + sA z1), s = a + g/a, t1 = b(B - y1)(B - y2) > 0, z1 < 0.  So Z0 > 0 and t1 Z0 - z1 S0 = (t1 Z - z1 S) / a > 0;  this is f1 f2 times something positive.
       Certificates: Z0 > 0 and f1 < 0 (305384_1a), Z0 > 0 and f2 > 0 (305384_1b).  Variables: h = H^2, y2 = H + e, B = y1 H / (H + r), g = h + p, X = g + q.
    2. k > 0:  U1 = (a + A)(a + h/A) and U2 = B^2 + kB + h are the powers of U(a) and W(B) for the circle 5, so U1 > a^2, U2 > B^2.  r > 0 is linear in g with the coefficient A(b - B) > 0, and r = bA(U1 - U2) for g = X:  U1 > U2.  d = sqrt U1 - sqrt U2 > 0.
       5 crosses the line 2:  |U(a) W(B)| is < d or > sqrt U1 + sqrt U2 > a + B.  So it is < d, c > c0 = (a^2 + B^2 - d^2) / 2aB.
       s1 > 0 and l1 < 0 for all c > -1 (the identities s1, l1).  E = (s1 L - l1 S) / ab(X - h) > 0 is concave in c and does not contain g, F = a^2 l1 + l0 > L > 0 because g > a^2, the coefficient of c in F is 2abA(X - h)(h - a^2).
       c1 = the larger one of c0 and -1.  E' <= 0 at c1 (certificate _d), so E > 0 also at c1.  h > a^2: certificate _h.  h < a^2:  F > 0 also at c1, certificate _a.
       Variables: a + h/A = q, a + A = l^2 q, l = 1 + m > 1, sqrt U1 = lq, w = h/A.  305384_2: c1 = c0 < 1, a = x + y, B = x + z, d = y + z.  305384_3: c1 = -1 > c0, d = a + B + e."""
    P = only(305384); a, b, c, A, B, g, h, k = GEN.values(); S, L, Z, r, D = ('second', 1, 3, 5), ('causal', (0, 1, 5), (1, 3, 5)), ('causal', (0, 4, 5), (1, 3, 5)), ('causal', (0, 2, 4), (1, 2, 5)), ('pair', 2, 5)
    P.raw(g=(('minor', (0, 1, 3, 4)), b*B - g), h=(('minor', (0, 1, 4, 5)), g - h), a=(('second', 0, 1, 2), g - a*a), b=(('side', (1, 3, 4), 2), b - B), A=(('second', 0, 3, 5), A*A - b*B), k=(('pair', 4, 5), (1 - c*c)*(k*k - 4*h)), k1=(('causal', (0, 4, 5), (2, 4, 5)), B*k + 2*h), k2=(('minor', (2, 3, 4, 5)), B*B + B*k + h))
    def split(x, y): i = VAR.index(y); u = C.from_dict({m[:i] + (m[i] - 1,) + m[i + 1:]: v for m, v in x.to_dict().items() if m[i]}); return u, x - u * GEN[y]        # x = u y + v
    def exactly(x, y): q, r = divmod(x, y); assert r == 0; return q
    (s1, s0), (l1, l0) = split(P.F[S], 'g'), split(P.F[L], 'g'); E = exactly(s1*l0 - l1*s0, a*b*(b*B - h)); E1 = E.derivative(VAR.index('c')); F = a*a*l1 + l0
    if any(m[VAR.index('g')] for x in (s1, l1, E, F) for m in x.to_dict()): raise Bad('305384, g')
    same(S=(split(P.F[S], 'c')[0], 2*a*A*(b*B - g)*(b*B - h)), E=(split(split(E, 'c')[0], 'c')[0], -4*a*A*A*(b*B - h)**2), F=(split(F, 'c')[0], -2*a*b*A*(b*B - h)*(h - a*a)))
    # 1.
    a, b, w, A, B, g, h, k = ring('a b w A B g h k'); P.put(a=a, b=b, c=w - 1, A=-A, B=B, g=g, h=h, k=-k); s = a + g/a;
    def parts(b, B, g, h, k, A):
        t1 = b*(B*B - B*k + h); z1 = B*b*b*k - 2*B*b*h - 2*b*b*h + b*h*k; S0 = A*A*(b*h - g*k + (B + b)*g - B*b*b) + 2*A*(b*B - g)*(b*B - h) + b*B*(B*g + B*h + b*h - b*B*k) - B*g*h
        return t1, z1, S0, A*A*(B*b**3 - B*b*h - b*b*g - 2*b*b*h + b*g*k + b*h*k - g*h) - B*b**3*h + B*b*b*g*k + B*b*b*h*k - 2*B*b*g*h - B*b*h*h - b*b*g*h + g*h*h
    t1, z1, S0, Z0 = parts(b, B, g, h, k, A); V = {**P.sub, 'c': a*0 - 1}; same(S=(at(P.F[S], V), a*(S0 + s*A*t1)), Z=(at(P.F[Z], V), a*(Z0 + s*A*z1)))
    H, e, r_, p, q, A = ring('H e r p q x'); h = H*H; y2 = H + e; y1 = h/y2; k = y1 + y2; B = y1*H/(H + r_); g = h + p; b = (g + q)/B; t1, z1, S0, Z0 = parts(b, B, g, h, k, A)
    f1 = B*h - B*H*b + B*H*A - B*b*k + B*b*A + H**3 + h*b - h*A + H*b*A - H*k*A; f2 = B*h + B*H*b - B*H*A - B*b*k + B*b*A - H**3 + h*b - h*A - H*b*A + H*k*A
    if not (positive(t1) and positive(-z1) and positive(b - y2) and agree(t1*Z0 - z1*S0, f1*f2)): raise Bad('305384, k < 0')
    certificate('305384_1a', {'L0': Z0, '-f1': -f1}); certificate('305384_1b', {'L0': Z0, 'f2': f2})
    # 2.
    a, b, w, A, B, g, h, k = ring('a b w A B g h k'); c = w - 1; P.put(a=a, b=b, c=c, A=-A, B=B, g=g, h=h, k=k); P.plus = core(2 - w),; X = b*B; U1 = (a + A)*(a + h/A); U2 = B*B + k*B + h; P.check(D=(D, (c - (a*a + B*B - U1 - U2)/(2*a*B))**2 - U1*U2/(a*B)**2))
    same(r=(at(P.F[r], P.sub), A*b*(U1 - U2) - A*(b - B)*(X - g)),
         s1=(at(s1, P.sub), a*b*(A - B)**2 + a*B*(A*A - h) + 2*a*A*(X - h)*(1 + c) + 2*a*A*h + A*(b*B*B + a*A*k + b*B*k + b*h)), l1=(-at(l1, P.sub), 2*a*b*b*A*(A - B) + a*h*(A*A - h) + 2*a*b*A*(X - h)*(1 + c) + 2*a*b*A*h + a*b*B*A*A + 2*a*b*A*A*k + b*b*A*B*k + 2*b*b*A*h + a*b*B*h + 2*b*A*B*h + b*A*h*k))
    if not (positive(U1 - a*a) and positive(U2 - B*B)): raise Bad('305384, k > 0')
    def rows(a, B, d, w, m, X, c):
        q = a + w; l = 1 + m; A = l*l*q - a; h = A*w; v = l*q - d; k = (v*v - B*B - h)/B; V = dict(a=a, b=X/B, c=c, A=-A, B=B, g=a*0, h=h, k=k)
        same(U=((a + A)*(a + h/A), (l*q)**2), V=(B*B + k*B + h, v*v)); return {'k>0': k, 'X>h': X - h, 'X>a2': X - a*a, 'X>B2': X - B*B, 'u>0': v, 'h>a2': h - a*a, 'a2>h': a*a - h, 'E': at(E, V), 'dE': at(E1, V), 'E2': at(F, V)}
    def three(name, R):                                                                     # every certificate can use only the rows of its case
        for n, own in ('d', ['dE']), ('h', ['h>a2', 'E']), ('a', ['a2>h', 'E', 'E2']): certificate(name + n, {k: R[k] for k in ['k>0', 'X>h', 'X>a2', 'X>B2', 'u>0'] + own})
    x, y, z, w, m, X = ring('x y z w m X'); a, B, d = x + y, x + z, y + z; R = rows(a, B, d, w, m, X, (a*a + B*B - d*d)/(2*a*B)); three('305384_2', R)
    a, B, w, m, e, X = ring('a B w m e X'); R = rows(a, B, a + B + e, w, m, X, a*0 - 1); three('305384_3', R)


def proved(i):
    """the state i after its proof was checked"""
    if i not in STATES or f'proof_{i}' not in globals(): raise Bad(f'no proof for {i}')
    globals()[f'proof_{i}'](); return state(i)
