"""chart.py -- the charts of the final states (proofs/keyflow/touchpt/<n>.json.gz), my own version, written from the description of the format.
No import from the repository.  What is shown here: the matching of a component M with a final state.

A chart writes a position in the basis V0..V3 of four of its points X_z, T_w, with Q(V_i, V_j) = -q_ij, and the planes and the other
points as polynomial vectors in q_ij and parameters x_0, x_1, ...  (class Chart, symbolic, with integer coefficients.)
test(P): is the position P (planes in the numbering of the lemma, over any field) in the chart, with everything different from 0 that
has to be different from 0?  If this holds at one sample of M it holds at every generic position of M (TREES.tex, Lemma 'final states').
rational(rnd): a rational position made by the chart (random parameters, the equation solved): used for the two patterns with six
conditions on one circle."""
import gzip, json, functools, itertools
from flint import fmpz_mpoly_ctx, Ordering, fmpq, fmpz
import alg
from alg import dot, Refuse, TRI, PAIRS, QUAD, rank, bil


def X3(a, b, c): return [-v for v in alg.X3(a, b, c)]     # the sign of the files: <X, y> = det[y, a, b, c] (needed to read the equations "solve")

NAMES = ['q01', 'q02', 'q03', 'q12', 'q13', 'q23'] + [f'x{i}' for i in range(24)]
R = fmpz_mpoly_ctx.get(NAMES, Ordering.degrevlex); G = R.gens(); ONE, NULL = R.constant(1), R.constant(0)
QN = {(0, 1): 0, (0, 2): 1, (0, 3): 2, (1, 2): 3, (1, 3): 4, (2, 3): 5}
E4 = [[ONE if i == j else NULL for j in range(4)] for i in range(4)]
GR = [[NULL if i == j else -G[QN[min(i, j), max(i, j)]] for j in range(4)] for i in range(4)]           # Q(V_i, V_j)
GA = alg.adj(GR)                                                                                       # det * inverse: the form on the planes


def Q(x, y): return bil(GR, x, y)
def QD(a, b): return bil(GA, a, b)
def content(L): return functools.reduce(lambda x, y: x.gcd(y), L)


def primitive(x):
    g = content(x)
    if g == 0: raise Refuse('chart: a zero vector')
    return [v / g for v in x]


def reflected(P, d):
    """the second zero of Q on the line of the zero P and d:  Q(d, d) P - 2 Q(P, d) d"""
    u, v = Q(d, d), Q(P, d); return [u * p - 2 * v * e for p, e in zip(P, d)]


def load(n, folder): return json.load(gzip.open(f'{folder}/{n}.json.gz', 'rt'))


class Chart:
    def __init__(s, d):
        t = lambda z: tuple(int(v) for v in z)
        s.Z = {t(z) for z, _ in d['Z']}; s.W = {t(w) for w, _ in d['W']}; s.base = [t(z) for z in d['base']]
        if len(set(s.base)) != 4 or not set(s.base) <= s.Z | s.W: raise Refuse('chart: basis')
        s.X = {z: E4[i] for i, z in enumerate(s.base)}; s.H = {}; s.log = []; s.E = None; s.nx = 0; s.first = []
        v = d.get('solve'); s.f = None
        if v: s.f = R.from_dict({tuple(e): c for c, e in v['factor']}); s.var, s.dir = v.get('for'), v.get('dir')
        for step in d['steps']: getattr(s, 'do_' + step[0])(*step[1:])
        if set(s.H) != set(range(6)) or set(s.X) != s.Z | s.W: raise Refuse('chart: not complete')
        if (s.E is None) != (s.f is None): raise Refuse('chart: equation')
        if s.f is not None:
            s.rest, r = divmod(s.E, s.f)
            if r != 0: raise Refuse('chart: the factor does not divide the equation')
            if [int(e) for _, e in s.f.factor()[1]] != [1]: raise Refuse('chart: factor not irreducible')
            s.A, s.B = s.solved_for()

    # f = A + B t for a parameter t, or f = A + B with parts of the degrees a, a + 1 in a direction
    def solved_for(s):
        w = s.dir if s.dir is not None else [int(i == s.var) for i in range(30)]
        if (s.dir is None) == (s.var is None): raise Refuse('chart: direction')
        parts = {}
        for m, c in s.f.to_dict().items(): parts.setdefault(sum(int(a) * int(b) for a, b in zip(m, w)), {})[tuple(int(e) for e in m)] = c
        k = sorted(parts)
        if len(k) != 2 or k[1] != k[0] + 1 or (s.dir is None and k[0] != 0): raise Refuse('chart: equation is not linear')
        A, B = (R.from_dict(parts[i]) for i in k)
        if s.dir is None: B = R.from_dict({tuple(e - (i == s.var) for i, e in enumerate(m)): c for m, c in parts[k[1]].items()})
        return A, B

    def new(s): s.nx += 1; return 6 + s.nx - 1

    def zero(s, x): return x == 0 or s.f is not None and divmod(x, s.f)[1] == 0

    def equation(s, E):
        if s.E is not None or s.f is None or E == 0: raise Refuse('chart: second equation')
        s.E = E

    def do_circle(s, c, cond, F):
        if c in s.H: raise Refuse('chart: circle twice')
        rows = []
        for t in cond:
            if t[0] == 't':                                                      # a second point of the common tangent at T_w: on the plane d, orthogonal to T_w, coordinate i = 0
                w = tuple(t[1]); d, = set(w) - {c}
                if w not in s.W or c not in w or w not in s.X or d not in s.H: raise Refuse('chart: tangent')
                rows.append(primitive(X3(s.H[d], [Q(s.X[w], e) for e in E4], E4[t[2]])))
            else:
                z = tuple(t)
                if c not in z or z not in s.X: raise Refuse('chart: condition')
                rows.append(s.X[z])
        r = len(rows)
        if r == 4:
            T = [x for k, x in enumerate(rows) if k != F]; s.H[c] = primitive(X3(*T)); s.equation(dot(s.H[c], rows[F])); s.log.append(('fix', c, T)); return
        if len(F) != 4 - r or sorted(set(F)) != list(F): raise Refuse('chart: free positions')
        L = [X3(*(rows + [E4[j] for j in F if j != f])) for f in F]
        if r == 3: s.H[c] = primitive(L[0]); s.log.append(('fix', c, rows)); return
        g = content([x for v in L for x in v]); L = [[x / g for x in v] for v in L]; xs = [s.new() for _ in F]; s.first.append(xs[0])
        s.H[c] = [sum((G[i] * v[j] for i, v in zip(xs, L)), NULL) for j in range(4)]; s.log.append(('free', c, rows, F, L, xs))

    def vec(s, c, a):
        if a[0] == 'v': _, i, j = a; h = s.H[c]; return [h[j] if k == i else -h[i] if k == j else NULL for k in range(4)]
        if c not in a or tuple(a) not in s.X: raise Refuse('chart: point on the circle')
        return s.X[tuple(a)]

    def new_point(s, z, c, X, known):
        X = primitive(X)
        if not s.zero(Q(X, X)) or not s.zero(dot(s.H[c], X)): raise Refuse('chart: the new point is not on the circle')
        for e in z:
            if e not in known and e in s.H: s.equation(dot(s.H[e], X))
        s.X[z] = X

    def do_point(s, z, c, y, a, b):
        z, y = tuple(z), tuple(y)
        if z in s.X or z not in s.Z | s.W or c not in z or c not in y or c not in s.H or y not in s.X: raise Refuse('chart: point')
        a, b = s.vec(c, a), s.vec(c, b); u, v = s.new(), s.new(); s.first.append(u)
        s.new_point(z, c, reflected(s.X[y], [G[u] * p + G[v] * q for p, q in zip(a, b)]), (c,)); s.log.append(('point', z, s.X[y], a, b, u, v))

    def do_second(s, z, c, d, y, i):
        z, y = tuple(z), tuple(y)
        if z in s.X or z not in s.Z | s.W or not {c, d} <= set(z) or not {c, d} <= set(y) or c == d or y not in s.X or not {c, d} <= set(s.H): raise Refuse('chart: second')
        Y = X3(s.H[c], s.H[d], E4[i]); s.new_point(z, c, reflected(s.X[y], Y), (c, d)); s.log.append(('second', z, s.X[y], Y))

    def do_triple(s, z):
        z = tuple(z)
        if z in s.X or z not in s.Z or not set(z) <= set(s.H): raise Refuse('chart: triple')
        T = [s.H[c] for c in z]; s.X[z] = primitive(X3(*T)); s.equation(Q(s.X[z], s.X[z])); s.log.append(('triple', z, T))

    def do_touch(s, w, a, b):
        w = tuple(w)
        if w in s.X or w not in s.W or {a, b} != set(w) or not {a, b} <= set(s.H): raise Refuse('chart: touch')
        a, b = s.H[a], s.H[b]; u = [QD(a, b) * p - QD(a, a) * q for p, q in zip(a, b)]; s.X[w] = primitive([dot(r, u) for r in GA])
        s.equation(QD(a, a) * QD(b, b) - QD(a, b) ** 2); s.log.append(('touch', w, [a, b]))

    # ---- evaluation

    def test(s, P, extra=()):
        """raises Refuse if the sample P does not fit;  returns the values of q, x in the field of P"""
        K = P.K; prop = lambda x, y: any(v != 0 for v in x) and any(v != 0 for v in y) and all(x[i] * y[j] == x[j] * y[i] for i, j in PAIRS4)
        if not alg.on_C(P, s.Z, s.W) or not alg.smooth(P, s.Z, s.W): raise Refuse('final state: not a regular sample')
        pt = {z: P.X(z) if z in s.Z else P.T(z) for z in s.Z | s.W}; V = [pt[z] for z in s.base]
        if rank(V) < 4: raise Refuse('final state: basis')
        inv = inverse(V, K); co = lambda x: [dot(x, [inv[i][j] for i in range(4)]) for j in range(4)]; pt = {z: co(x) for z, x in pt.items()}
        H = {c: [dot(P.H[c], v) for v in V] for c in range(6)}; val = [K(0)] * 30; half = K(1) / K(2)
        for (i, j), n in QN.items(): val[n] = -bil(P.B, V[i], V[j]) * half
        ev = lambda p: evaluate(p, val, K); evs = lambda x: [ev(v) for v in x]
        for t in s.log:
            if t[0] == 'fix':
                if rank([evs(r) for r in t[2]]) < 3 or not prop(evs(s.H[t[1]]), H[t[1]]): raise Refuse(f'final state: circle {t[1]}')
            elif t[0] == 'free':
                _, c, rows, F, L, xs = t; rr = [evs(r) for r in rows]
                if rank(rr) < len(rr): raise Refuse(f'final state: circle {c}, conditions')
                for i, f, v in zip(xs, F, L):
                    y = ev(v[f])
                    if y == 0: raise Refuse(f'final state: circle {c}, basis')
                    val[i] = H[c][f] / y
                if evs(s.H[c]) != H[c]: raise Refuse(f'final state: circle {c}')
            elif t[0] == 'point':
                _, z, y, a, b, u, v = t; y, a, b = evs(y), evs(a), evs(b)
                if rank([y, a, b]) < 3: raise Refuse(f'final state: point {z}, vectors')
                N = alg.kernel([list(r) for r in zip(y, a, b, pt[z])], 4, K)                  # alpha y + u a + v b + delta X_z = 0
                if len(N) != 1 or N[0][3] == 0: raise Refuse(f'final state: point {z}')
                val[u], val[v] = N[0][1], N[0][2]
                if not prop(evs(s.X[z]), pt[z]): raise Refuse(f'final state: point {z}')
            elif t[0] == 'second':
                _, z, y, Y = t
                if rank([evs(y), evs(Y)]) < 2 or not prop(evs(s.X[z]), pt[z]): raise Refuse(f'final state: second point {z}')
            elif not prop(evs(s.X[t[1]]), pt[t[1]]): raise Refuse(f'final state: {t[0]} {t[1]}')
        if any(v == 0 for v in val[:6 + s.nx]): raise Refuse('final state: a parameter is 0')
        if s.f is not None and (ev(s.f) != 0 or ev(s.rest) == 0 or ev(s.A) == 0 or ev(s.B) == 0): raise Refuse('final state: equation')
        for p in extra:
            if ev(p) == 0: raise Refuse('final state: a polynomial of a fact is 0')
        return val

    def rational(s, rnd, K, size=5):
        """a rational position of the chart: random parameters, the equation solved for its variable"""
        for _ in range(400):
            val = [fmpq(rnd.randint(1, size), rnd.randint(1, 3)) for _ in range(6)] + [fmpq(rnd.choice((-1, 1)) * rnd.randint(1, size), rnd.randint(1, 3)) for _ in range(24)]
            if s.f is not None:
                A, B = evaluate(s.A, val, K), evaluate(s.B, val, K)
                if A == 0 or B == 0: continue
                if s.dir is None: val[s.var] = -A / B
                else: t = -A / B; val = [v * t ** int(w) for v, w in zip(val, s.dir)]           # A(t.v) + B(t.v) = t^a (A + t B)
            ev = lambda p: evaluate(p, val, K); H = [[ev(x) for x in s.H[c]] for c in range(6)]; B = [[2 * ev(x) for x in r] for r in GR]; P = alg.Pos(K, H, B)
            try:
                if alg.general(P) and alg.on_C(P, s.Z, s.W) and alg.smooth(P, s.Z, s.W) and alg.det4(B) != 0: return P
            except Refuse: pass
        raise Refuse('no rational position')


PAIRS4 = list(itertools.combinations(range(4), 2))


def inverse(M, K):
    n = len(M); A, piv = alg.rref([list(r) + [K(int(i == j)) for j in range(n)] for i, r in enumerate(M)]); return [r[n:] for r in A]


def evaluate(p, val, K):
    s = K(0)
    for m, c in p.to_dict().items():
        t = K(int(c))
        for v, e in zip(val, m):
            e = int(e)
            if e == 1: t = t * v
            elif e: t = t * v ** e
        s = s + t
    return s


# ------------------------------------------------------------------ the quantities whose signs are the facts of touchpt.py, from the geometry

def facts_nonzero(P, Z, W, base):
    """[(name, value)] of all quantities that touchpt.facts gives a sign to, computed from the planes, Q and the special points of P
    (no chart).  A name with value 0 can be no strict fact at a generic position."""
    K = P.K; B = P.B; H = P.H; A = alg.adj(B); pt = {z: P.X(z) if len(z) == 3 else P.T(z) for z in list(Z) + list(W)}; out = []
    X = {t: P.X(t) for t in TRI}; out.append((('det',), alg.det4(B)))
    for i, j in itertools.combinations(range(4), 2): out.append((('q', i, j), bil(B, pt[base[i]], pt[base[j]])))
    for S in QUAD: out.append((('minor', S), alg.det4([H[c] for c in S])))
    special = {z: (x, set(z)) for z, x in pt.items()}
    for z in Z:
        for x, y in itertools.combinations(z, 2):
            if sum({x, y} <= set(q) for q in Z) > 1: continue
            u, v = P.line((x, y)); Y = u if rank([u, pt[z]]) == 2 else v; q = [bil(B, Y, Y) * p - 2 * bil(B, pt[z], Y) * r for p, r in zip(pt[z], Y)]
            special['second', x, y] = q, {x, y}; out.append((('second', x, y), bil(B, q, pt[z])))
    for n, (x, circles) in special.items():
        for d in range(6):
            if d not in circles: out.append((('side', n, d), dot(H[d], x)))
        if n != base[0]: out.append((('future sign', n), bil(B, x, pt[base[0]])))
    for t, u in itertools.combinations_with_replacement(TRI, 2): out.append((('Q', t, u), bil(B, X[t], X[u])))
    for t in TRI:
        for w in W: out.append((('Q', t, w), bil(B, X[t], pt[w])))
    for c, d in PAIRS:
        out.append((('disc', c, d), alg.disc(B, H[c], H[d]))); out.append((('Q*', c, d), bil(A, H[c], H[d])))
    for c in range(6):
        out.append((('Q*', c), bil(A, H[c], H[c]))); L = [x for x, circles in special.values() if c in circles]
        for a, b, d in itertools.combinations(range(len(L)), 3): out.append((('order', c, a, b, d), K(int(rank([L[a], L[b], L[d]]) == 3))))
    return out
