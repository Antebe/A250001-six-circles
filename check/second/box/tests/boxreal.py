"""boxreal: the rows of the box certificates at true drawings (reality test, written for this review).
For a drawing (data/wit_6.txt), a gauge and both representations of plane 5: the drawing is written in the frame (exframe.py,
exact rationals), its case is found in my enumeration, its search tree and its point x in the chart are computed, and every row that
boxrows accepts for this case (all of the kinds s, l, C, N; random ones of the kinds P, F, V, D, Q2, with random allowed arguments, on
random boxes that contain x) is evaluated exactly at (Q, x), as the polynomial that the checker uses.
  strict rows (s, l, P, C, N, F, D) must be > 0;  V and Q2 must be >= 0;  the weights of the box must be > 0;
  the value of the polynomial times the removed factor c x^k must be the value from the definition (Gram numbers of the triple points);
  the planes, Q, tau and the 20 triple points of the chart must be those of the drawing (frame_check, exact, from the circles).
With REPO=1 (cwd = repository src/) the same candidates are offered to the repository's tanverify.Box (comparison): the verdicts and the
polynomials must be the same.
usage: boxreal.py SOURCE N SEED      SOURCE: near (one flip from the maps of the class), near2 (two flips), random, own (drawable class maps)"""
import sys, os, json, random, itertools, collections, time
from fractions import Fraction
from math import gcd
import boxrows as BR
from boxrows import CS, TK, FR, arr, Bad, dec, enc
import drawing as DW, realframe as RF, exframe as XF
import flint
ROOT = '/tmp/six-circles'
TRI = FR.TRI; PAIRS = list(itertools.combinations(TRI, 2))
GAUGES = [(0, 1, 2, 3, 5, 4), (0, 5, 1, 2, 3, 4), (0, 1, 2, 5, 3, 4), (5, 0, 1, 2, 3, 4), (0, 1, 2, 3, 4, 5), (0, 1, 5, 2, 3, 4)]      # the gauges of the 62 files
Z = flint.fmpz


def lines_of(source, n, seed):
    rng = random.Random(seed)
    if source == 'random': L = DW.read_lines(n, seed); rng.shuffle(L); return L
    near = json.load(open(ROOT + '/a6-verify/keyflow/out/near.json')); ids = near[{'near': 'd1', 'near2': 'd2', 'own': 'd0'}[source]]
    ids = set(ids if n >= len(ids) else rng.sample(ids, n)); L = [l for l in open(DW.WIT) if int(l.split(None, 1)[0]) in ids]; rng.shuffle(L); return L


class Point:
    """a drawing in the chart: Q as integers (common positive factor), x_e = p_e / r_e"""
    def __init__(s, F):
        s.t = BR.search_tree(F.g); s.P = BR.paths(s.t); s.x = BR.x_of_g(s.t, F.g); root = F.g[s.t[0]]
        assert root == max(F.g) and all(0 < v < 1 for v in s.x) and tuple(v * root for v in BR.g_of_x(s.P, s.x)) == tuple(F.g)
        d = 1
        for v in F.q: d = d * v.denominator // gcd(d, v.denominator)
        s.q = [Z(int(v * d)) for v in F.q]; s.qq = [s.q[m] * s.q[n] for m, n in BR.QQN]; s.p = [Z(v.numerator) for v in s.x]; s.r = [Z(v.denominator) for v in s.x]; s.pw = {}
        s.X = {}; s.g = {}; s.rho = {}

    def mono(s, a, n):
        """x^a prod r_e^n_e, an integer when 0 <= a <= n (a may be negative: then r^(n - a), and p^a is left to the caller)"""
        k = (a, n)
        if k not in s.pw:
            v = Z(1)
            for e in range(3): v *= s.p[e] ** a[e] * s.r[e] ** (n[e] - a[e])
            s.pw[k] = v
        return s.pw[k]

    def value(s, row, n, U):
        """value of {unknown: poly} (exponents 0 .. n) times prod r^n"""
        out = Z(0)
        for u, p in row.items():
            t = Z(0)
            for a, c in p.items(): t += c * s.mono(dec(a), n)
            out += U[u] * t
        return out

    def vec(s, R, t):
        """X_t at the point, times prod r_e"""
        if t not in s.X: s.X[t] = [sum((c * s.mono(dec(a), (1, 1, 1)) for a, c in p.items()), Z(0)) for p in R.X[t]]
        return s.X[t]

    def Qv(s, v, w):
        out = Z(0)
        for n, (a, b) in enumerate(BR.QP): out += s.q[n] * (v[a] * w[b] if a == b else v[a] * w[b] + v[b] * w[a])
        return out

    def G(s, R, a, b):
        """Q(X_a, X_b) times prod r_e^2"""
        k = (min(a, b), max(a, b))
        if k not in s.g: s.g[k] = s.Qv(s.vec(R, a), s.vec(R, b))
        return s.g[k]


def det(M):
    """determinant by expansion along the first row (independent of frame.py)"""
    return M[0][0] if len(M) == 1 else sum((-1) ** c * M[0][c] * det([r[:c] + r[c + 1:] for r in M[1:]]) for c in range(len(M)) if M[0][c])


def frame_check(F, D, R, pt):
    """exact: the frame describes this drawing.  (1) the planes in the coordinates y = A X are the planes of the circles, and tau_i H_i > 0 is
    the disc of the code, up to positive factors; (2) Q is the Lorentz form; (3) the triple points of the chart at x satisfy
    H_d(X_abc) = det[H_d, H_a, H_b, H_c] for all six planes, with plane 5 divided by the largest gap."""
    root = F.g[pt.t[0]]; H = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)] + [[Fraction(1)] * 4]; pos = {sym: n for n, sym in enumerate(F.order)}; cum = [Fraction(0)]
    for g in F.g: cum.append(cum[-1] + g / root)
    H.append([cum[pos[k]] - cum[pos[0]] for k in range(1, 5)])                                    # a, b, c, d from the order and the gaps
    for i in range(6):
        c = D.c[F.inv[i]]; h = [sum(H[i][r] * F.A[r][a] for r in range(4)) for a in range(4)]; w = [RF.J[a] * c[a] for a in range(4)]; n = next(a for a in range(4) if w[a]); f = h[n] / w[n]
        if any(h[a] != f * w[a] for a in range(4)): return 'planes'
        if F.tau[i] * f * -D.sigma[F.inv[i]] * F.fut <= 0: return 'tau'
    q = [[0] * 4 for _ in range(4)]
    for (a, b), v in zip(BR.QP, pt.q): q[a][b] = q[b][a] = int(v)
    G = [[sum(q[r][t] * F.A[r][a] * F.A[t][b] for r in range(4) for t in range(4)) for b in range(4)] for a in range(4)]; f = G[0][0]
    if f <= 0 or any(G[a][b] != (f * RF.J[a] if a == b else 0) for a in range(4) for b in range(4)): return 'quadratic form'
    rr = Fraction(int(pt.r[0] * pt.r[1] * pt.r[2]))
    for t in TRI:
        X = [Fraction(int(v)) / rr for v in pt.vec(R, t)]
        if any(sum(a * b for a, b in zip(H[d], X)) != det([H[d]] + [H[i] for i in t]) for d in range(6)): return f'triple point {t}'
    return None


def fr(a, b=1): return flint.fmpq(a, b)


def meaning(r, R, pt):
    """the value of a row by its definition, as an exact rational (not reduced for the quadratic kinds; linear forms: reduced form)"""
    k = r[0]; r2 = Z(1)
    for e in range(3): r2 *= pt.r[e] ** 2
    Q = lambda a, b: fr(pt.G(R, a, b), r2)
    if k == 's': return (1 if pt.G(R, r[1], r[1]) > 0 else -1) * Q(r[1], r[1])
    if k == 'l': return r[3] * Q(r[1], r[2])
    if k == 'C': return Q(r[1], r[2]) ** 2 - Q(r[1], r[1]) * Q(r[2], r[2])
    if k == 'N': return Q(r[1], r[1]) * Q(r[2], r[2]) - Q(r[1], r[2]) ** 2
    if k == 'F': _, x, u, a, v, b = r; return a * b * (Q(u, x) * Q(x, v) - Q(x, x) * Q(u, v))
    if k == 'V': _, u, x, y, sg = r; f = Q(u, x) + sg * Q(u, y); return f ** 2 - Q(u, u) * (Q(x, x) + Q(y, y) + 2 * sg * Q(x, y))
    raise KeyError(k)


def removed(pt, lo, d):
    v = fr(d)
    for e in range(3): v *= fr(pt.p[e], pt.r[e]) ** lo[e]
    return v


def random_box(rng, x):
    """a box that contains x, from random cuts as in the files"""
    B = [(Fraction(0), Fraction(1))] * 3
    for _ in range(rng.choice((0, 0, 1, 2, 3, 5, 8))):
        e = rng.randrange(3); lo, hi = B[e]; q = rng.choice((2, 2, 3, 4, 5)); p = rng.randrange(1, q); m = lo + (hi - lo) * Fraction(p, q)
        if x[e] == m: continue
        B[e] = (lo, m) if x[e] < m else (m, hi)
    return tuple(B)


def random_poly(rng, kmax=2):
    E = {tuple(rng.choice((0, 0, 1, 1, 2)[:3 + kmax]) for _ in range(3)) for _ in range(rng.choice((1, 1, 2, 3)))}; return tuple((e, rng.randint(1, 5)) for e in sorted(E))


def test_case(R, pt, rng, st, bad, tag, repo=None, scale=1):
    """all rows of one case at one drawing"""
    C = R.case
    def check(kind, val, strict, what):
        st[kind] += 1
        if val < 0 or (strict and val == 0): st['NEGATIVE ' + kind] += 1; bad(f'{tag} {kind} {what} value {float(val) if abs(val) < 10 ** 300 else val > 0}')
        if val == 0: st['zero ' + kind] += 1
    def poly_check(r, row, n, lo, d, U):
        """polynomial value against the definition"""
        den = Z(1)
        for e in range(3): den *= pt.r[e] ** n[e]
        st['definition compared'] += 1
        if fr(pt.value(row, n, U), den) * removed(pt, lo, d) != meaning(r, R, pt): st['WRONG POLYNOMIAL ' + r[0]] += 1; bad(f'{tag} polynomial of {r}')
    lin = []
    for r in [('s', t) for t in TRI] + [('l', a, b, sg) for a, b in PAIRS for sg in (1, -1)]:
        try: F, n = R.lin(r)
        except Bad: F = None
        if repo: repo.compare_lin(r, F, n if F else None)
        if F is None: continue
        lin.append(r); check(r[0], pt.value(F, n, pt.q), True, r)
        out = {m: {a: (C.side[r[1]] if r[0] == 's' else r[3]) * c for a, c in p.items()} for m, p in (R.q(r[1], r[1]) if r[0] == 's' else R.q(r[1], r[2])).items()}
        _, _, lo, d = BR.reduce(out); poly_check(r, F, n, lo, d, pt.q)
    # quotient rows: many pairs with few monomials (those whose sum has common powers of x are the interesting ones), then nested ones
    D = []; tries = 0
    while len(D) < 60 * scale and tries < 1500 * scale:
        tries += 1; f, g = rng.choice(lin), rng.choice(lin); m1 = ((0, 0, 0), 1),; m2 = ((0, 0, 0), 1),
        if rng.random() < .5: m1 = random_poly(rng)
        if rng.random() < .3: m2 = random_poly(rng)
        if f == g: continue
        r = ('D', f, m1, g, m2); s = {}
        for q, m in ((f, m1), (g, m2)):
            for u, p in R.lin(q)[0].items(): BR.padd_to(s.setdefault(u, {}), BR.pmul(p, {enc(*e): c for e, c in m}))
        try: _, _, lo, d = BR.reduce(s)
        except Bad: st['D identically 0 (refused)'] += 1; continue
        if lo == (0, 0, 0) and d == 1 and rng.random() < .97: continue
        D.append(r); st['D with common powers'] += lo != (0, 0, 0)
    for _ in range(20 * scale):
        if D: f = rng.choice(D); g = rng.choice(D + lin); D.append(('D', f, random_poly(rng), g, random_poly(rng)) if rng.random() < .5 else ('D', g, random_poly(rng), f, random_poly(rng)))
    val = {}
    def redval(r):
        """value of the reduced form of a linear row, from the definition"""
        if r not in val:
            if r[0] == 'D':
                s = {}; v = fr(0)
                for q, m in (r[1:3], r[3:5]):
                    mu = sum((c * fr(pt.p[0], pt.r[0]) ** e[0] * fr(pt.p[1], pt.r[1]) ** e[1] * fr(pt.p[2], pt.r[2]) ** e[2] for e, c in m), fr(0)); v += mu * redval(q)
                    for u, p in R.lin(q)[0].items(): BR.padd_to(s.setdefault(u, {}), BR.pmul(p, {enc(*e): c for e, c in m}))
                _, _, lo, d = BR.reduce(s); val[r] = v / removed(pt, lo, d)
            else:
                F, n = R.lin(r); den = Z(1)
                for e in range(3): den *= pt.r[e] ** n[e]
                val[r] = fr(pt.value(F, n, pt.q), den)
        return val[r]
    good = []
    for r in D:
        try: F, n = R.lin(r)
        except Bad as e: st['D refused: ' + str(e)[:40]] += 1; continue
        good.append(r); v = pt.value(F, n, pt.q); check('D', v, True, r); den = Z(1)
        for e in range(3): den *= pt.r[e] ** n[e]
        st['definition compared'] += 1
        if fr(v, den) != redval(r): st['WRONG POLYNOMIAL D'] += 1; bad(f'{tag} polynomial of {r}')
        if repo: repo.compare_lin(r, F, n)
    # quadratic rows
    cand = [('C', a, b) for a, b in PAIRS] + [('N', a, b) for a, b in PAIRS]
    inside = [t for t in TRI if C.side[t] == -1]; outside = [t for t in TRI if C.side[t] == 1]; lifts = [(t, sg) for t in TRI for sg in (1, -1)]
    cand += [('P', rng.choice(lin + good), rng.choice(lin + good)) for _ in range(120 * scale)]
    fs = []
    for _ in range(4000):
        x = rng.choice(outside); u, a = rng.choice(lifts); v, b = rng.choice(lifts)
        if x not in (u, v): fs.append(('F', x, u, a, v, b))
        if len(fs) >= 700 * scale: break
    cand += fs
    cand += [('V', rng.choice(TRI), rng.choice(TRI), rng.choice(TRI), rng.choice((1, -1))) for _ in range(60 * scale)]
    if inside: cand += [('V', rng.choice(inside), rng.choice(TRI), rng.choice(TRI), rng.choice((1, -1))) for _ in range(200 * scale)]
    for r in cand:
        try: F, n, strict = R.row(r)
        except Bad as e:
            st['refused ' + r[0]] += 1
            if repo: repo.compare_row(r, None, None)
            continue
        v = pt.value(F, n, pt.qq); check(r[0], v, strict, r)
        if r[0] == 'P':
            den = Z(1)
            for e in range(3): den *= pt.r[e] ** n[e]
            st['definition compared'] += 1
            if fr(v, den) != redval(r[1]) * redval(r[2]): st['WRONG POLYNOMIAL P'] += 1; bad(f'{tag} polynomial of {r}')
        elif r[0] in 'CNV' or rng.random() < .3:
            raw = raw_row(R, r); _, _, lo, d = BR.reduce(raw); poly_check(r, F, n, lo, d, pt.qq)
        if repo: repo.compare_row(r, F, n)
        # a column: a weight on a random box
        if rng.random() < .1:
            box = random_box(rng, pt.x); BF = BR.BoxFrame(box); a = tuple(rng.randrange(4) for _ in range(3)); b = tuple(rng.randrange(4) for _ in range(3)); W = BF.weight(a, b)
            st['weights'] += 1
            if pt.value({0: W}, tuple(x + y for x, y in zip(a, b)), [Z(1)]) <= 0: st['WEIGHT NOT POSITIVE'] += 1; bad(f'{tag} weight {box} {a} {b}')
    # Q2: random vectors on random boxes; a third of them close to a multiple of X_U, where the row is close to 0
    for _ in range(60 * scale if inside else 0):
        U = rng.choice(inside); box = random_box(rng, pt.x); BF = BR.BoxFrame(box); near = rng.random() < .33; comp = []
        XU = pt.vec(R, U); top = max(abs(int(z)) for z in XU)
        for a in range(4):
            if not near and rng.random() < .35: continue
            sh = tuple(rng.choice((0, 0, 1)) for _ in range(3)); d = tuple(rng.choice((0, 0, 1)) for _ in range(3)); J = [j for j in itertools.product(*(range(z + 1) for z in d)) if rng.random() < .8] or [(0, 0, 0)]
            if near: sh = d = (0, 0, 0); J = [(0, 0, 0)]
            L = tuple((j, int(Fraction(int(XU[a]) * 2 ** 21, top)) if near else rng.randint(-2 ** 21, 2 ** 21)) for j in J)
            comp.append((a, sh, d, L))
        if not comp: continue
        w = tuple((rng.randrange(3), rng.randrange(3)) for _ in range(3)); r = ('Q2', U, tuple(comp), w)
        W = BF.q2(R, r)
        if not W: st['Q2 identically 0'] += 1; continue
        E = [dec(a) for p in W.values() for a in p]; mn = tuple(min(min(e[i] for e in E), 0) for i in range(3)); n = tuple(max(e[i] for e in E) - mn[i] for i in range(3)); s0 = enc(*mn)
        W2 = {u: {a - s0: c for a, c in p.items()} for u, p in W.items()}; v = pt.value(W2, n, pt.qq); check('Q2 near X_U' if near else 'Q2', v, False, r)
        # the definition: the vector v(x) as numbers
        x = [fr(a, b) for a, b in zip(pt.p, pt.r)]; vec = [fr(0)] * 4
        for a, sh, d, L in comp:
            t = fr(0)
            for j, c in L:
                z = fr(c)
                for e in range(3): z *= (BF.H[e] - BF.den[e] * x[e]) ** (d[e] - j[e]) * (BF.den[e] * x[e] - BF.L[e]) ** j[e]
                t += z
            vec[a] = t / (x[0] ** sh[0] * x[1] ** sh[1] * x[2] ** sh[2])
        rr = fr(1, pt.r[0] * pt.r[1] * pt.r[2]); xu = [z * rr for z in XU]; q = lambda y, z: sum((pt.q[m] * (y[a] * z[b] if a == b else y[a] * z[b] + y[b] * z[a]) for m, (a, b) in enumerate(BR.QP)), fr(0))
        we = fr(1)
        for e in range(3): we *= (BF.H[e] - BF.den[e] * x[e]) ** w[e][0] * (BF.den[e] * x[e] - BF.L[e]) ** w[e][1]
        den = fr(1)
        for e in range(3): den *= fr(pt.r[e]) ** n[e] * x[e] ** (-mn[e])
        st['definition compared'] += 1
        if fr(v) / den != we * (q(xu, vec) ** 2 - q(xu, xu) * q(vec, vec)): st['WRONG POLYNOMIAL Q2'] += 1; bad(f'{tag} polynomial of {r}')
        if repo: repo.compare_q2(r, W, box)


def raw_row(R, r):
    """the row before the reduction (same formulas as ChartRows.row)"""
    k = r[0]; q = R.q; P = BR.product
    if k == 'C': out = P(q(r[1], r[2]), q(r[1], r[2])); return P(q(r[1], r[1]), q(r[2], r[2]), -1, out)
    if k == 'N': out = P(q(r[1], r[2]), q(r[1], r[2]), -1); return P(q(r[1], r[1]), q(r[2], r[2]), 1, out)
    if k == 'F': _, x, u, a, v, b = r; out = P(q(u, x), q(x, v), a * b); return P(q(x, x), q(u, v), -a * b, out)
    if k == 'V':
        _, u, x, y, sg = r; v = []
        for p, w in zip(R.X[x], R.X[y]): z = dict(p); BR.padd_to(z, w, sg); v.append(z)
        return R.square_gap(u, v)
    raise KeyError(k)


class Repo:
    """comparison with the repository's rows on a box (tanverify.Rows and tanverify.Box)"""
    def __init__(s, st, bad): s.st, s.bad = st, bad

    def load(s, A, p, order, tau, fut, P):
        import tanreal as TR
        hits, cross = TR.repo_case(A, p, order, tau, fut)
        if len(hits) != 1: s.st['REPO: case not found'] += 1; s.box = None; return False
        s.TV = TR.TV; s.R = TR.TV.Rows(order, hits[0][1], cross); s.P = P; s.box = TR.TV.Box(s.R, [tuple(x) for x in P], ((Fraction(0), Fraction(1)),) * 3, (9, 9, 9)); return True

    def mine(s, F, quad): return {(('QQ', *BR.QQN[u]) if quad else ('Q', u)): {dec(a): c for a, c in p.items()} for u, p in F.items()}

    def compare_lin(s, r, F, n):
        try: G, m = s.box.row(r)
        except (s.TV.Bad, KeyError): G = None
        s.st['repo verdicts compared'] += 1
        if (G is None) != (F is None): s.st[f'repo verdict differs {r[0]} (mine {F is not None})'] += 1; s.st['DIFFERENT VERDICT'] += 1; s.bad(f'verdict {r} mine {F is not None}'); return
        if G is not None:
            s.st['repo polynomials compared'] += 1
            if s.mine(F, False) != G or tuple(m) != tuple(n): s.st['DIFFERENT POLYNOMIAL'] += 1; s.bad(f'polynomial {r}')

    def compare_row(s, r, F, n):
        try: G, m = s.box.row(r)
        except (s.TV.Bad, KeyError): G = None
        s.st['repo verdicts compared'] += 1
        if (G is None) != (F is None): s.st[f'repo verdict differs {r[0]} (mine {F is not None})'] += 1; s.st['DIFFERENT VERDICT'] += 1; s.bad(f'verdict {r} mine {F is not None}'); return
        if G is not None:
            s.st['repo polynomials compared'] += 1
            if s.mine(F, True) != G or tuple(m) != tuple(n): s.st['DIFFERENT POLYNOMIAL'] += 1; s.bad(f'polynomial {r}')

    def compare_q2(s, r, W, box):
        B = s.TV.Box(s.R, [tuple(x) for x in s.P], box, (9, 9, 9)); rr = ('Q2', (r[1],), r[2], r[3]); G = B.squares(rr); G = {n: {e: c for e, c in p.items() if c} for n, p in G.items()}; G = {n: p for n, p in G.items() if p}
        s.st['repo polynomials compared'] += 1
        if s.mine(W, True) != G: s.st['DIFFERENT POLYNOMIAL'] += 1; s.bad(f'polynomial {r} {box}')


def main():
    source, N, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); L = lines_of(source, N, seed); codes = arr.read_codes(TK.DATA, [int(l.split(None, 1)[0]) for l in L]); st = collections.Counter(); rng = random.Random(seed); t0 = time.time(); nb = [0]
    def bad(s):
        nb[0] += 1
        if nb[0] < 40: print('PROBLEM', s, flush=True)
    trees = collections.Counter(); use = os.environ.get('REPO') == '1'
    for num, l in enumerate(L):
        i = int(l.split(None, 1)[0])
        try: D = DW.Drawing(l, codes[i])
        except ValueError as e: st['drawing not usable: ' + str(e)[:40]] += 1; continue
        A = D.AR.cxs(); p = rng.choice(GAUGES) if rng.random() < .7 else tuple(rng.sample(range(6), 6)); st['drawings'] += 1
        for f5 in (False, True):
            F = XF.ExFrame(D, p, f5); hits, B = F.find_case(A)
            if len(hits) != 1: st['NO CASE OR MORE THAN ONE'] += 1; bad(f'{i} {p} {f5}: {len(hits)} cases'); continue
            if len(set(F.g)) < 4: st['two equal gaps'] += 1; continue
            C = TK.Case(F.order, hits[0][1]); pt = Point(F); R = BR.ChartRows(C, pt.P); st['cases'] += 1; w = frame_check(F, D, R, pt); st['frames checked'] += 1
            if w: st['WRONG FRAME'] += 1; bad(f'{i} {p} {f5}: {w}')
            trees[BR.TREES.index(pt.t)] += 1; repo = None
            if use and CS.coherent(B) is not None: repo = Repo(st, bad); repo = repo if repo.load(A, p, F.order, F.tau, hits[0][1]['fut'], pt.P) else None; st['cases compared with the repository'] += repo is not None
            test_case(R, pt, rng, st, bad, f'{i} {p} {f5}', repo)
        if num % 20 == 19: print('progress', num + 1, 'of', len(L), round(time.time() - t0), 's', 'problems', nb[0], flush=True)
    print('TREES', dict(sorted(trees.items()))); print('RESULT', json.dumps(dict(sorted(st.items())), indent=1)); print('problems', nb[0], 'seconds', round(time.time() - t0))


if __name__ == '__main__': main()
