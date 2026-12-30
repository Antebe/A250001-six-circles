"""alg.py -- the algebra of the tree states of Section 14.3, written from the text by the second referee.
No import from the repository.  Everything works over a prime field (GF(p)) and over the rational numbers (QQ).

A position is (H, B): H = six linear forms h_0..h_5 (rows of 4 numbers), B = the symmetric 4x4 matrix with B(x, y) = 2 Q(x, y).
Points on planes and all event polynomials are computed directly with entries that are polynomials in the time t
(python-flint nmod_poly / fmpq_poly), by cofactors and Pluecker coordinates.  degen.py gets its polynomials by interpolation of
bordered determinants;  nothing of it is used here.

  X(a, b, c)    the common point of three planes: X_j = the cofactors, so <X, y> = det[a, b, c, y]
  disc(B, c, d) B(Y1, Y1) B(Y2, Y2) - B(Y1, Y2)^2 for the basis Y1, Y2 of the line L_cd with Y1 ^ Y2 = *(c ^ d)
  T(w)          the double zero of B on L_w
  plane c       det(B on the plane c) = c adj(B) c^T          sphere: det B
"""
import itertools, random
from flint import nmod, nmod_poly, fmpq, fmpq_poly, fmpz

PAIRS = list(itertools.combinations(range(6), 2)); TRI = list(itertools.combinations(range(6), 3)); QUAD = list(itertools.combinations(range(6), 4))
MON = list(itertools.combinations_with_replacement(range(4), 2))


class Refuse(Exception):
    """the algebra does not confirm the step"""


# ------------------------------------------------------------------ fields

class GF:
    def __init__(s, p):
        assert fmpz(p).is_prime() and p > 2 ** 40
        s.p = p; s.name = f'GF({p})'

    def __call__(s, a): return nmod(int(a) % s.p, s.p)

    def poly(s, L): return nmod_poly([int(v) for v in L], s.p)

    def rand(s, r): return nmod(r.randrange(s.p), s.p)

    def roots(s, f): return [r for r, _ in f.roots()]

    def is_square(s, a):
        a = int(a) % s.p
        return a == 0 or pow(a, (s.p - 1) // 2, s.p) == 1


class QField:
    """the rational numbers; random numbers are small"""
    name = 'QQ'

    def __init__(s, size=9): s.size = size

    def __call__(s, a): return fmpq(a) if not isinstance(a, fmpq) else a

    def poly(s, L): return fmpq_poly([s(v) for v in L])

    def rand(s, r):
        return fmpq(r.choice([-1, 1]) * r.randint(1, s.size), r.randint(1, 3))

    def roots(s, f):
        return [r for r, _ in f.roots()]

    def is_square(s, a):
        a = fmpq(a)
        if a == 0: return True
        n, d = fmpz(a.p), fmpz(a.q)
        return n > 0 and (n * d).is_square() if hasattr(n, 'is_square') else n > 0 and fmpz(int(n * d)).sqrtrem()[1] == 0


# ------------------------------------------------------------------ linear algebra (own elimination)

def rref(M):
    """(reduced rows, pivots) of a matrix over a field"""
    M = [list(r) for r in M]; piv = []; r = 0
    if not M: return [], []
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; iv = 1 / M[r][c]; M[r] = [x * iv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0: f = M[i][c]; M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == len(M): break
    return M[:r], piv


def rank(M): return len(rref(M)[1])


def kernel(M, n, K):
    """a basis of {v : M v = 0}, vectors of length n"""
    R, piv = rref(M) if M else ([], []); free = [c for c in range(n) if c not in piv]; out = []
    for f in free:
        v = [K(0)] * n; v[f] = K(1)
        for row, c in zip(R, piv): v[c] = -row[f]
        out.append(v)
    return out


def dot(x, y):
    s = x[0] * y[0]
    for a, b in zip(x[1:], y[1:]): s = s + a * b
    return s


def X3(a, b, c):
    """the common point of three planes; <X, y> = det[a, b, c, y]"""
    m = lambda i, j, k: a[i] * (b[j] * c[k] - b[k] * c[j]) - a[j] * (b[i] * c[k] - b[k] * c[i]) + a[k] * (b[i] * c[j] - b[j] * c[i])
    return [-m(1, 2, 3), m(0, 2, 3), -m(0, 1, 3), m(0, 1, 2)]


def det4(M): return dot(X3(M[0], M[1], M[2]), M[3])


def bil(B, x, y): return dot(x, [dot(r, y) for r in B])


def minor3(B, i, j):
    """the determinant of B without row i and column j"""
    R = [r for r in range(4) if r != i]; C = [c for c in range(4) if c != j]; m = [[B[r][c] for c in C] for r in R]
    return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])


def adj(B): return [[minor3(B, j, i) * (1 if (i + j) % 2 == 0 else -1) for j in range(4)] for i in range(4)]


def pluecker(c, d):
    """Y1 ^ Y2 = *(c ^ d) for the line of two planes, as {(i, j): number}, i < j"""
    w = lambda i, j: c[i] * d[j] - c[j] * d[i]
    return {(0, 1): w(2, 3), (0, 2): -w(1, 3), (0, 3): w(1, 2), (1, 2): w(0, 3), (1, 3): -w(0, 2), (2, 3): w(0, 1)}


def disc(B, c, d):
    P = pluecker(c, d); K = list(P); s = None
    for a, (i, j) in enumerate(K):
        for k, l in K[a:]:
            u = P[i, j] * P[k, l] * (B[i][k] * B[j][l] - B[i][l] * B[j][k])
            if (k, l) != (i, j): u = u + u
            s = u if s is None else s + u
    return s


def quad(x, y=None):
    """the row r with r . q = B(x, y) for q = (q_ij, i <= j), Q(x, x) = sum q_ij x_i x_j"""
    y = x if y is None else y
    return [x[i] * y[j] + x[j] * y[i] for i, j in MON]


def matrix(q):
    """the matrix B = 2 Q from the ten coefficients"""
    B = [[None] * 4 for _ in range(4)]
    for (i, j), v in zip(MON, q): B[i][j] = B[j][i] = v if i != j else v + v
    return B


# ------------------------------------------------------------------ positions

class Pos:
    """H: six planes, B: the matrix 2Q, over the field K"""
    def __init__(s, K, H, B): s.K, s.H, s.B = K, H, B; s._X = {}; s._T = {}

    def X(s, z):
        if z not in s._X: s._X[z] = X3(*(s.H[c] for c in z))
        return s._X[z]

    def line(s, w):
        """two independent points of the line of the planes w"""
        N = kernel([s.H[c] for c in w], 4, s.K)
        if len(N) != 2: raise Refuse('two equal planes')
        return N

    def T(s, w):
        """the double zero of B on L_w"""
        if w not in s._T:
            u, v = s.line(w); uu, uv, vv = bil(s.B, u, u), bil(s.B, u, v), bil(s.B, v, v)
            if uu * vv - uv * uv != 0: raise Refuse(f'the circles {w} do not touch')
            if uu == 0 and vv == 0: raise Refuse(f'the form is 0 on the line of {w}')          # then uv = 0 too
            x = [vv * a - uv * b for a, b in zip(u, v)] if vv != 0 else [uv * a - uu * b for a, b in zip(u, v)]
            s._T[w] = x
        return s._T[w]

    def points(s, Z, W): return [s.X(z) for z in sorted(Z)] + [s.T(w) for w in sorted(W)]


def on_C(P, Z, W):
    """are the equations of C(Z, W) true?"""
    return all(bil(P.B, P.X(z), P.X(z)) == 0 for z in Z) and all(disc(P.B, P.H[c], P.H[d]) == 0 for c, d in W)


def smooth(P, Z, W):
    """are the forms R -> R(X_z, X_z), R(T_w, T_w) independent?"""
    R = [quad(x) for x in P.points(Z, W)]; return rank(R) == len(R)


def linear(P, Z, W):
    """the rows of the |Z| + 2|W| linear conditions on Q for fixed planes and points T_w"""
    return [quad(P.X(z)) for z in sorted(Z)] + [quad(P.T(w), y) for w in sorted(W) for y in P.line(w)]


def tied(P, Z, W): return rank(linear(P, Z, W)) == len(Z) + 2 * len(W)


def general(P): return all(det4([P.H[c] for c in s]) != 0 for s in QUAD)


# ------------------------------------------------------------------ samples of the main component  M0(Z, W)

def main_sample(K, Z, W, rnd, tries=200):
    """a random position of the vector bundle over (h, T) with |Z| + 2|W| independent linear conditions on Q"""
    for _ in range(tries):
        H = [[K.rand(rnd) for _ in range(4)] for _ in range(6)]; P = Pos(K, H, None)
        if not general(P): continue
        for w in W:
            u, v = P.line(w); a, b = K.rand(rnd), K.rand(rnd); P._T[w] = [a * x + b * y for x, y in zip(u, v)]
        R = linear(P, Z, W)
        if rank(R) < len(R): continue
        N = kernel(R, 10, K)
        if not N: return None
        co = [K.rand(rnd) for _ in N]; q = [dot(co, [v[i] for v in N]) for i in range(10)]; P = Pos(K, H, matrix(q))
        try:
            if on_C(P, Z, W) and smooth(P, Z, W) and det4(P.B) != 0: return P
        except Refuse: continue
    return None


# ------------------------------------------------------------------ pencils

def keeps(Z, W, p):
    """the rule of the text for a pencil that keeps a state"""
    a, b, D = p
    if D < 2: return all(a in z or b in z for z in list(Z) + list(W))
    return all(b not in z or a in z for z in Z) and all(b not in w or set(w) == {a, b} for w in W)


class Path:
    """the way of the position P along the pencil p = (a, b, D):  D = 0, 1: Q +- t h_a h_b;  D = 2, 3: h_b +- t h_a.
    H, B have entries that are polynomials in t."""
    def __init__(s, P, Z, W, p):
        K = P.K; a, b, D = s.p = p; s.P, s.K, s.Z, s.W = P, K, set(Z), set(W); s.sg = 1 if D in (0, 2) else -1; one = K.poly([1])
        s.up = lambda v: [one * x for x in v]                                                   # numbers -> constant polynomials
        s.H = [s.up(h) for h in P.H]; s.B = [s.up(r) for r in P.B]; t = K.poly([0, s.sg])
        if D < 2: s.B = [[s.B[i][j] + t * (P.H[a][i] * P.H[b][j] + P.H[a][j] * P.H[b][i]) for j in range(4)] for i in range(4)]
        else: s.H[b] = [x + t * y for x, y in zip(s.H[b], P.H[a])]
        s.adj = adj(s.B); s.g = [[K.rand(random.Random(f'g{i}')) + i for i in range(4)], [K.rand(random.Random(f'k{i}')) - i for i in range(4)]]
        s.flat = [] if D > 1 or a == b else [c for c in range(6) if c not in (a, b) and tuple(sorted((a, c))) in s.W and tuple(sorted((b, c))) in s.W]

    def at(s, t):
        """the position at the time t (a number of the field)"""
        ev = lambda f: f(t); return Pos(s.K, [[ev(x) for x in h] for h in s.H], [[ev(x) for x in r] for r in s.B])

    def X(s, z): return X3(*(s.H[c] for c in z))

    def of(s, pair): return [z for z in s.Z if set(pair) <= set(z)]

    # ---- the event functions.  Each entry: name -> (polynomial, the exact degree that the text predicts for a generic position)

    def minor(s, S): return det4([s.H[c] for c in S])

    def flip(s, R): x = s.X(R); return bil(s.B, x, x)

    def pair(s, c, d): return disc(s.B, s.H[c], s.H[d])

    def touch(s, c, d):
        z = s.of((c, d))[0]; return bil(s.B, s.up(s.P.X(z)), X3(s.H[c], s.H[d], s.up(s.g[0])))

    def meet(s, w): return dot(s.H[s.p[1]], s.up(s.P.T(w)))

    def sphere(s): return dot(s.B[0], [s.adj[j][0] for j in range(4)])

    def plane(s, c): return bil(s.adj, s.H[c], s.H[c])

    def table(s):
        """{name: (f, degree)} for everything that moves, with the structural factors taken out (see TREES.tex, table of events)"""
        a, b, D = s.p; Z, W = s.Z, s.W; out = {}; srt = lambda *c: tuple(sorted(c)); inW = lambda c, d: srt(c, d) in W
        if D < 2:
            for R in TRI:
                if R in Z or a in R or b in R: continue
                if any(len(s.of(c)) > 1 for c in itertools.combinations(R, 2)): continue           # the two crossings of a pair are fixed points
                out['flip', R] = s.flip(R), 1
            for c, d in PAIRS:
                if (c, d) in W or {a, b} & {c, d}: continue
                n = len(s.of((c, d)))
                if n > 1: continue
                if n == 1: out['touch', (c, d)] = s.touch(c, d), 0 if a == b else 1
                else: out['pair', (c, d)] = s.pair(c, d), 2 if a != b else 1
            out['sphere'] = s.sphere(), 1 if a == b or inW(a, b) else 2
            for c in range(6):
                if c in (a, b): continue
                out['plane', c] = s.plane(c), (0 if inW(a, c) else 1) if a == b else 1 if srt(a, b, c) in Z else 2
            for c in s.flat:                                                                    # c touches a and b: Q_t on c is s(t) h_a h_b + m l^2
                f = out['plane', c][0]; g = f.gcd(f.derivative())
                if g.degree() != 1 or f.degree() != 2 or f % (g * g) != 0: raise Refuse(f'flat circle {c}: plane {f}')
                for name in list(out):
                    if name == 'sphere' or name[0] in ('plane', 'pair') and (name[1] == c or name[0] == 'pair' and c in name[1]):
                        f, n = out[name]; k = 0
                        while f.degree() > 0 and f % g == 0: f = f // g; k += 1
                        want = 2 if name == ('plane', c) else 1
                        if k != want: raise Refuse(f'flat circle {c}: factor of {name} {k} times')
                        out[name] = f, n - k
                out['flat', c] = g, 1
        else:
            for S in QUAD:
                if b in S and a not in S: out['minor', S] = s.minor(S), 1
            for w in W:
                if b not in w: out['meet', w] = s.meet(w), 0 if a in w else 1
            for R in TRI:
                if R in Z or b not in R or a in R: continue
                c, d = (e for e in R if e != b)
                if inW(c, d): continue                                                          # const * h_b(T_cd)^2: the event 'meet'
                zs = s.of((c, d))
                if len(zs) > 1: continue
                f = s.flip(R); n = 1 if srt(a, c, d) in Z else 2
                if zs and a not in zs[0]:
                    g = s.minor(srt(b, *zs[0]))
                    if f % g != 0: raise Refuse(f'factor of flip {R}')
                    f = f // g; n -= 1
                out['flip', R] = f, n
            for d in range(6):
                if d in (a, b): continue
                q = srt(b, d)
                if q in W: raise Refuse('the pencil does not keep the state')
                zs = s.of(q)
                if zs: out['touch', q] = s.touch(*q), 1
                else: out['pair', q] = s.pair(*q), 1 if inW(a, d) else 2
            out['plane', b] = s.plane(b), 2
        return out

    def constants(s):
        """the functions that the pencil does not change, for the names that are not in the table: they must not be 0 at a realization"""
        a, b, D = s.p; out = {}
        for R in TRI:
            if R in s.Z: continue
            moves = not ({a, b} & set(R)) if D < 2 else b in R and a not in R
            if not moves: out['flip', R] = s.flip(R)
        for c, d in PAIRS:
            if (c, d) in s.W: continue
            moves = not ({a, b} & {c, d}) if D < 2 else (b in (c, d) and a not in (c, d))
            if not moves: out['pair', (c, d)] = s.pair(c, d)
        return out

    def single(s, log=None):
        """no two events at one time and no event twice, at this sample, with the degrees as formal degrees.  Raises Refuse if not"""
        T = s.table()
        for x, (f, n) in T.items():
            if f == 0: raise Refuse(f'{x} is identically 0')
            if f.degree() > n: raise Refuse(f'{x}: degree {f.degree()} > {n}')
            if f.degree() < n:
                if log is not None: log.append((x, f.degree(), n))
                raise Refuse(f'{x}: degree {f.degree()} < {n} at this sample')                 # a stricter rule than in degen.py; see REVIEW.md
        L = [(x, f, x[0] == 'plane') for x, (f, n) in T.items() if f.degree() > 0]
        for x, f, pl in L:
            if not pl and f.gcd(f.derivative()).degree() > 0: raise Refuse(f'{x} has a double zero')
        for (x, f, p1), (y, g, p2) in itertools.combinations(L, 2):
            if not (p1 and p2) and f.gcd(g).degree() > 0: raise Refuse(f'{x} and {y} together')
        return T


def moved_state(Z, W, x):
    """(Z, W) after the event x = (kind, circles)"""
    kind, c = x
    if kind == 'flip': return set(Z) | {c}, set(W)
    if kind in ('collapse', 'create', 'pair'): return set(Z), set(W) | {c}
    return set(Z), set(W)


# ------------------------------------------------------------------ other samples of the same component, and the components after an event

def vary(P, Z, W, rnd, tries=60):
    """another regular point of the component of P: first Q changes in the linear space of the forms with the same X_z and the same tangents
    L_w at T_w, then each plane in the linear space of the planes with the same X_z and L_w.  Both families are irreducible (TREES.tex)."""
    K = P.K; start = P
    for _ in range(tries):
        P = start; N = kernel(linear(P, Z, W), 10, K); co = [K.rand(rnd) for _ in N]; q = [dot(co, [v[i] for v in N]) for i in range(10)]; P = Pos(K, P.H, matrix(q))
        try:
            if not (on_C(P, Z, W) and smooth(P, Z, W)): continue
            for c in rnd.sample(range(6), 6):
                rows = [P.X(z) for z in Z if c in z] + [y for w in W if c in w for y in P.line(w)]; N = kernel(rows, 4, K); co = [K.rand(rnd) for _ in N]
                H = [list(h) for h in P.H]; H[c] = [dot(co, [v[i] for v in N]) for i in range(4)]; R = Pos(K, H, P.B)
                if general(R) and on_C(R, Z, W) and smooth(R, Z, W): P = R
            if P.H != start.H or P.B != start.B: return P
        except Refuse: continue
    raise Refuse('no other sample of the component')


def event_poly(P, Z, W, p, x):
    """(f_x, its degree at a generic position, Path) for x = (kind, circles)"""
    w = Path(P, Z, W, p); f, n = w.table()['flip' if x[0] == 'flip' else 'pair', x[1]]; return f, n, w


def irreducible(P, Z, W, p, x, rnd, tries=60):
    """(degree, number of samples looked at, was there one at which f_x of degree 2 has a discriminant that is not a square):
    then f_x does not factor over the functions on M, so the positions with the event x form one component"""
    f, n, w = event_poly(P, Z, W, p, x)
    if n == 1: return 1, 1, True
    for k in range(tries):
        if f.degree() == 2 and not P.K.is_square(f[1] * f[1] - 4 * f[0] * f[2]): return 2, k + 1, True
        P = vary(P, Z, W, rnd); f, n, w = event_poly(P, Z, W, p, x)
    return 2, tries, False


def after(P, Z, W, p, x, rnd, tries=60):
    """([samples for every component of the set of the positions with the event x], degree, samples looked at, irreducible)"""
    n, k, irr = irreducible(P, Z, W, p, x, rnd, tries)
    for _ in range(tries):
        f, n, w = event_poly(P, Z, W, p, x); r = P.K.roots(f) if f.degree() == n else []
        if len(r) == n: return [w.at(t) for t in (r[:1] if irr else r)], n, k, irr
        P = vary(P, Z, W, rnd)
    raise Refuse(f'no sample with the event {x}')
