"""five.py -- my charts and facts for the five end states of fivept, and the cases of signs.  No import from the repository.

Coordinates (u, v) of the plane along two of the lines, c = the cosine of the angle between the axes, |(u, v)|^2 = u^2 + v^2 + 2 c u v.   A point is the vector (1, u, v, |.|^2), infinity is (0, 0, 0, 1);
a circle is the form H0 + H1 u + H2 v + H3 |.|^2.   Q(P, P') = - |P - P'|^2 / 2 for vectors with first coordinate 1:  Q = x1 y1 + x2 y2 + c (x1 y2 + x2 y1) - (x0 y3 + x3 y0) / 2;  future = first coordinate > 0, or 0 and the last > 0."""
import itertools, functools
from flint import fmpz_mpoly_ctx, Ordering
import facts
from arr import C6, Bad

NAMES = ['a', 'b', 'c', 'A', 'B', 'g', 'h', 'k']; CTX = fmpz_mpoly_ctx.get(NAMES, Ordering.degrevlex); GEN = dict(zip(NAMES, CTX.gens())); a, b, c, A, B, g, h, k = CTX.gens(); ONE, ZERO = CTX.constant(1), CTX.constant(0)
INF = [ZERO, ZERO, ZERO, ONE]; ORI = [ONE, ZERO, ZERO, ZERO]
U = lambda x: [ONE, x, ZERO, x * x]                                                                  # the point (x, 0)
V = lambda x: [ONE, ZERO, x, x * x]                                                                  # the point (0, x)
N = [(1 + g) ** 2, a * (1 + g), b * g * (1 + g), a * a + b * b * g * g + 2 * c * a * b * g]          # ((a, 0) + g (0, b)) / (1 + g), times (1 + g)^2

# id: circles as forms with H3 = 0 (lines) or by three conditions;  'points': the five X_z;   nonzero: parameters that are not 0
# circle through (x, 0), (x', 0): the coefficients are H0 = x x', H1 = -(x + x') for H3 = 1;  in the same way on the other axis
LINE_U = [ZERO, ZERO, ONE, ZERO]                                                                     # v = 0
LINE_V = [ZERO, ONE, ZERO, ZERO]                                                                     # u = 0
line = lambda x, y: [-x * y, y, x, ZERO]                                                             # through (x, 0) and (0, y)


def through(P, R, *extra):
    """the form with H . P = 0 for the three conditions (vectors or conditions on the coefficients), without common factors"""
    M = [P, R, *extra]; H = [(-1) ** j * facts_det3([[r[i] for i in range(4) if i != j] for r in M]) for j in range(4)]; d = functools.reduce(lambda x, y: x.gcd(y), H)
    if d == 0: raise Bad('conditions')
    H = [divmod(x, d) for x in H]; assert all(r == 0 for _, r in H); H = [q for q, _ in H]
    if any(dot(H, r) != 0 for r in M): raise Bad('circle')
    return H


def facts_det3(m): return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
def dot(x, y): return sum((p * q for p, q in zip(x, y)), ZERO)
def power(x): return [ONE, ZERO, ZERO, -x]                                                           # H0 = x H3: the power of the origin is x
def cu(x): return [ZERO, ONE, ZERO, -x]                                                              # H1 = x H3
def cv(x): return [ZERO, ZERO, ONE, -x]                                                              # H2 = x H3


CHART = {
    98346: {'inf': (1, 3, 5), 'points': {(0, 1, 2): U(a), (0, 2, 3): V(b), (1, 4, 5): U(A), (3, 4, 5): V(B)}, 'nonzero': 'ABghk',
            'circles': {1: LINE_U, 3: LINE_V, 5: line(A, B), 0: through(U(a), V(b), power(g)), 2: through(U(a), V(b), power(h)), 4: through(U(A), V(B), power(k))}},
    279344: {'inf': (0, 1, 2), 'points': {(0, 2, 4): U(a), (1, 2, 3): V(b), (0, 4, 5): U(A), (1, 3, 5): V(B)}, 'nonzero': 'ABk',
             'circles': {0: LINE_U, 1: LINE_V, 2: line(a, b), 3: through(V(b), V(B), cu(g)), 4: through(U(a), U(A), cv(h)), 5: through(U(A), V(B), power(k))}},
    305384: {'inf': (0, 2, 4), 'points': {(0, 1, 2): U(a), (2, 3, 4): V(B), (1, 3, 4): V(b), (0, 3, 5): U(A)}, 'nonzero': 'ABgh',
             'circles': {0: LINE_U, 4: LINE_V, 2: line(a, B), 3: through(U(A), V(b), V(B)), 1: through(U(a), V(b), power(g)), 5: through(U(A), power(h), cv(k))}},
    233621: {'inf': (2, 4, 5), 'points': {(2, 3, 4): ORI, (0, 1, 2): U(A), (0, 3, 4): V(B), (1, 3, 5): N}, 'nonzero': 'ABghk',
             'circles': {2: LINE_U, 4: LINE_V, 5: line(a, b), 0: through(U(A), V(B), power(k)), 1: through(U(A), N, power(h)), 3: through(ORI, V(B), N)}},
    107525: {'inf': (1, 4, 5), 'points': {(1, 2, 4): ORI, (0, 3, 4): U(A), (0, 1, 2): V(B), (2, 3, 5): N}, 'nonzero': 'ABghk',
             'circles': {4: LINE_U, 1: LINE_V, 5: line(a, b), 0: through(U(A), V(B), power(k)), 3: through(U(A), N, power(h)), 2: through(ORI, V(B), N)}}}


def Q2(x, y): return 2 * (x[1] * y[1] + x[2] * y[2]) + 2 * c * (x[1] * y[2] + x[2] * y[1]) - x[0] * y[3] - x[3] * y[0]          # 2 Q
def QS(x, y): return x[1] * y[1] + x[2] * y[2] - c * (x[1] * y[2] + x[2] * y[1]) - 2 * (1 - c * c) * (x[0] * y[3] + x[3] * y[0])      # (1 - c^2) Q*
def X(f, p, q):
    """e(X) = det[e, f, p, q]"""
    M = (f, p, q); return [(-1) ** j * facts_det3([[r[i] for i in range(4) if i != j] for r in M]) for j in range(4)]


def polynomials(S, i):
    """[(name, [polynomials], unknown signs, sign)] for the state S of fivept"""
    C = CHART[i]; H = C['circles']; Z = dict(C['points']); Z[C['inf']] = INF; vec = {}
    if set(Z) != set(S.z) or S.w: raise Bad('state')
    for z, v in Z.items():
        if Q2(v, v) != 0 or any(dot(H[x], v) != 0 for x in z): raise Bad('an incidence does not hold')
        for d in C6:
            if d not in z and dot(H[d], v) == 0: raise Bad('a fourth circle')
        vec['Z', z] = v, ([] if v is INF or v[0] == 1 or v is N else [v[0]])                          # future: first coordinate 1 or a square, or infinity
    for z in S.z:
        for x, y in itertools.combinations(z, 2):
            if sum({x, y} <= set(t) for t in S.z) > 1: continue
            v = Z[z]; res = None
            for e in range(4):                                                                        # Y = a point of the line of x and y, not X_z
                Y = X(H[x], H[y], [ONE if j == e else ZERO for j in range(4)]); w = [Q2(Y, Y) * p - 2 * Q2(v, Y) * q for p, q in zip(v, Y)]
                if all(t == 0 for t in w): continue
                d = functools.reduce(lambda p, q: p.gcd(q), w); w = [divmod(t, d)[0] for t in w]
                if res is not None and w != res and w != [-t for t in res]: raise Bad('second crossing')
                res = res or w
            if Q2(res, res) != 0 or dot(H[x], res) != 0 or dot(H[y], res) != 0: raise Bad('second crossing')
            n = [res[0]] if res[0] != 0 else [res[3]]                                                 # the sign that makes the vector a future vector
            vec[S.second(x, y)] = res, n
    F = facts.facts(S, list(vec), [('Z', z) for z in S.z]); out = [(('angle',), [1 - c * c], (), 1)]; Xt = {t: X(*[H[d] for d in t]) for t in facts.TRIPLES}
    for name, ex, circles, glob, sign in F:
        t = ex[0]
        if t == 'one': p = []
        elif t == 'det': p = [dot(H[ex[1]], X(*[H[d] for d in ex[2:]]))]
        elif t == 'at': v, n = vec[ex[1]]; p = [dot(H[ex[2]], v)] + n
        elif t == 'QQ': p = [Q2(Xt[ex[1]], Xt[ex[2]])]
        elif t == 'QF': v, n = vec[ex[2]]; p = [Q2(Xt[ex[1]], v)] + n
        elif t == 'disc': x, y = ex[1:]; p = [QS(H[x], H[x]) * QS(H[y], H[y]) - QS(H[x], H[y]) ** 2]
        elif t == 'dual': p = [QS(H[ex[1]], H[ex[2]])]
        elif t == 'ord':
            d = ex[1]; pts = [vec[p] for p in ex[2:]]; M = X(*[v for v, _ in pts]); w = next(j for j in range(4) if H[d][j] != 0)
            if any(M[w] * H[d][j] != M[j] * H[d][w] for j in range(4)): raise Bad('order')
            p = [M[w], H[d][w]] + pts[0][1] + pts[1][1] + pts[2][1]
        if any(x == 0 for x in p): raise Bad(f'{name} is always 0')
        out.append((name, p, tuple(f'o{d}' for d in circles) + glob, sign))
    return out


def cases_factored(F):
    """the facts as (name, numbers of the irreducible polynomials with odd exponents, unknown signs, sign), and these polynomials"""
    no = {}; polys = []; FF = []; cache = {}
    def split(p):
        u, L = p.factor(); t = CTX.constant(u); s = 1 if u > 0 else -1; K = set()
        for f, e in L: t *= f ** int(e)
        if t != p: raise Bad('factorization')
        for f, e in L:
            f_ = f if f.leading_coefficient() > 0 else -f
            if int(e) % 2 == 0: continue
            if f_ != f: s = -s
            n = no.setdefault(str(f_), len(polys))
            if n == len(polys): polys.append(f_)
            K ^= {n}
        return s, frozenset(K)
    for name, P, un, sign in F:
        s = sign; K = frozenset()
        for p in P:
            if str(p) not in cache: cache[str(p)] = split(p)
            s *= cache[str(p)][0]; K ^= cache[str(p)][1]
        FF.append((name, K, un, s))
    return FF, polys, None


def cases(i, F):
    """the cases of signs as in system.sign_cases, but with parameters that may have any sign (c, and the ones that are not in 'nonzero'); a, b > 0.
    yields (signs of the parameters, facts {polynomial number: sign}, relations, polynomials)"""
    FF, polys, _ = cases_factored(F)
    nz = CHART[i]['nonzero']; glob = [f'o{d}' for d in C6] + ['o', "o'"]; idx = {n: j for j, n in enumerate(glob)}
    for j in range(len(polys)): idx[j] = len(idx)
    for sv in itertools.product((1, -1), repeat=len(nz)):
        sg = {n: 0 for n in NAMES}; sg.update(a=1, b=1, **dict(zip(nz, sv))); K0 = {}
        for j, p in enumerate(polys):
            S = {(1 if co > 0 else -1) * functools.reduce(lambda x, y: x * y, [sg[n] ** (int(e) % 2) for n, e in zip(NAMES, m)], 1) for m, co in p.to_dict().items()}
            if len(S) == 1 and 0 not in S: K0[j] = S.pop()
        rows = {}; ok = True
        for name, K, un, s in FF:
            mask = 0; bit = s < 0
            for j in K:
                if j in K0: bit ^= K0[j] < 0
                else: mask ^= 1 << idx[j]
            for u in un: mask ^= 1 << idx[u]
            for p, (m, t) in rows.items():
                if mask >> p & 1: mask ^= m; bit ^= t
            if not mask:
                if bit: ok = False; break
                continue
            p = (mask & -mask).bit_length() - 1
            for r, (m, t) in list(rows.items()):
                if m >> p & 1: rows[r] = m ^ mask, t ^ bit
            rows[p] = mask, bit
        if not ok: continue
        rel = []
        for p, (m, t) in rows.items():
            K = [j for j in range(len(polys)) if m >> idx[j] & 1]
            if p < len(glob): continue
            if len(K) == 1: K0[K[0]] = -1 if t else 1
            else: rel.append((frozenset(K), -1 if t else 1))
        yield {n: v for n, v in sg.items()}, K0, rel, polys, FF


def sign_of_fact(name, K0, FF):
    """the sign of the fact's own polynomial product in the case (without unknown signs), None if it is not determined"""
    for n, K, un, s in FF:
        if n == name:
            if any(j not in K0 for j in K): return None
            return functools.reduce(lambda x, y: x * y, [K0[j] for j in K], 1)
    raise Bad(name)
