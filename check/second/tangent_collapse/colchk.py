"""colchk: my own checker for the collapse certificates (proofs/collapse/<id>.json.gz), written for this review from paper sections
11 and 13; no repository code is used.  What is checked, and how:
  * the arrangement from data/arr_6.txt (arr.py); (c, s) admissible, the pairs (T1, T2) and the events of both directions
    (colevents.py, my own derivation);
  * for every ordinary part and every run: my own case enumeration of its gauge (cases.py); a key is refuted in the gauge when
    every case of mine with this key is refuted by some entry of the file with the same order and tau (entries are matched to cases
    by trying them: an entry refutes a case only if all its terms are valid terms of that case);
  * runs: the equations of (T1, T2, event) with all their circles in the planes 0..4 of the gauge; V0 = their solution space
    (exact basis); the equations must be independent; every strict term must not vanish identically on V0;
  * terms L (product of two rows of the case), D, N, A, S of Lemma 11.1 (R, C, H are refused: no file uses them);
  * the 14 charts of a case cover the chamber, the boxes tile the unit cubes; box trees with 'flip', 'split', 'cut', 'boxes';
    cones of a bisection tree;
  * every identity: the multipliers are positive (exact), and the identity, a polynomial in the box coordinates and in the
    coordinates of V0, is tested at random points modulo two random 61-bit primes (Schwartz-Zippel).  THIS PART IS PROBABILISTIC:
    a false identity passes a single test with probability below 1e-16; every box is tested at two points modulo each of two primes.
    Terms are divided by their largest monomial in the chart coordinates as in the file format (computed here symbolically).
  * the logic of section 13: for every pair a direction such that every event of that direction is refuted for every key that the
    ordinary parts leave open, by a run of (T1, T2, event) or of (T1, T2)."""
import sys, os, json, itertools, random, time, gc
from fractions import Fraction
from math import lcm, gcd
TOOLS = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, TOOLS)
import frame as FR, cases as CS, arr, colevents as CE, jstream

SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; DATA = SIX + '/check/work/data/arr_6.txt'
CERTDIR = os.environ.get('CERTDIR', SIX + '/proofs/collapse')
PAIRS = [(a, b) for a in range(4) for b in range(a, 4)]
RNG = random.SystemRandom()


def random_prime(lo=2 ** 60, hi=2 ** 61):
    import sympy
    while True:
        p = RNG.randrange(lo, hi) | 1
        if sympy.isprime(p): return p


# two random primes per run: a nonzero integer polynomial with coefficients of B bits is divisible by at most B/60 such primes, out of about
# 2^60 / 42 primes in the range, so the chance that a random prime kills a nonzero identity is below 10^-13 even for B = 10^5
PRIMES = [random_prime(), random_prime(), 2305843009213693951]


class Bad(Exception): pass


# ---------------------------------------------------------------- polynomials in three chart variables: {(e0, e1, e2): int}
def p3mul(a, b):
    out = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2]); t = out.get(k, 0) + v1 * v2
            if t: out[k] = t
            else: out.pop(k, None)
    return out


def p3add(a, b, f=1):
    out = dict(a)
    for k, v in b.items():
        t = out.get(k, 0) + f * v
        if t: out[k] = t
        else: out.pop(k, None)
    return out


def content(polys):
    """the exponent of the largest monomial that divides all polynomials (None if all are 0)"""
    ex = [e for p in polys for e in p]
    if not ex: return None
    return tuple(min(e[j] for e in ex) for j in range(3))


def shift(p, c): return {tuple(a - b for a, b in zip(e, c)): v for e, v in p.items()}


class Chart:
    """coordinates of a leaf: final coordinates v; x = X(v) (polynomials, identity for monomial charts); gaps g = x^E (root gap 1).
    'two' = True for flip charts: terms are divided by their x-content first and then by their v-content."""
    def __init__(s, E, X=None, two=False):
        s.E = [tuple(r) for r in E]; s.X = X; s.two = two; s.pc = {}
        s.key = (tuple(s.E), None if X is None else tuple(tuple(sorted(p.items())) for p in X), two)

    def gpoly(s, p):
        """a polynomial in the gaps written in x"""
        out = {}
        for e, c in p.items():
            k = tuple(sum(e[a] * s.E[a][j] for a in range(4)) for j in range(3)); out[k] = out.get(k, 0) + c
        return {k: v for k, v in out.items() if v}

    def compose(s, p):
        """p(x) with x = X(v)"""
        out = {}
        for e, c in p.items():
            t = {(0, 0, 0): c}
            for j in range(3):
                for _ in range(e[j]): t = p3mul(t, s.X[j])
            out = p3add(out, t)
        return out

    def forms_content(s, vec):
        """contents (x stage, v stage) of a vector of polynomials in g; None if it vanishes"""
        P = [s.gpoly(p) for p in vec]; cx = content(P)
        if cx is None: return None
        if not s.two: return (cx, (0, 0, 0))
        P = [s.compose(shift(p, cx)) for p in P]; cv = content(P)
        return (cx, cv)

    def quad_content(s, entries):
        """contents of a quadratic form given by its coefficient polynomials (in g)"""
        return s.forms_content(entries)

    def point(s, v, p):
        """x = X(v) modulo p"""
        if s.X is None: return list(v)
        return [sum(c * pow(v[0], e[0], p) * pow(v[1], e[1], p) * pow(v[2], e[2], p) for e, c in s.X[j].items()) % p for j in range(3)]

    def gaps(s, x, p): return [pow(x[0], s.E[a][0], p) * pow(x[1], s.E[a][1], p) * pow(x[2], s.E[a][2], p) % p for a in range(4)]


def ident(): return [{(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}]


# ---------------------------------------------------------------- terms of a case on V0
class TermSet:
    def __init__(s, order, cs, B):
        """B: basis of V0 as a list of d integer vectors of length 10 (q = sum r_j B_j)"""
        s.F = FR.Frame(order); s.cs = cs; s.B = B; s.d = len(B)
        s.lin = cs['lin']; s.side = cs['side']; s.cross = cs['cross']; s.non = cs['non']
        s.inside = {t for t, w in cs['side'].items() if w == -1}
        s.arcs = set()
        for t, c in cs['fut'].items():
            for e, (P, cP, R, cR) in cs['sector'].items(): s.arcs |= {(t, c, P, cP, R, cR), (t, c, R, cR, P, cP)}
        s.lf = {}; s.cache = {}; s.qcache = {}; s.ccache = {}

    def lform(s, a, b):
        """Q(X_a, X_b) restricted to V0: d polynomials in g"""
        k = (a, b) if a <= b else (b, a)
        if k not in s.lf:
            X, Y = s.F.X[k[0]], s.F.X[k[1]]
            q = [FR.pmul(X[i], Y[i]) if i == j else FR.padd(FR.pmul(X[i], Y[j]), FR.pmul(X[j], Y[i])) for i, j in PAIRS]
            s.lf[k] = [{e: c for e, c in FR.padd({}, {}).items()} for _ in range(0)] or [{} for _ in range(s.d)]
            for j, bv in enumerate(s.B):
                acc = {}
                for n in range(10):
                    if bv[n] and q[n]: acc = FR.padd(acc, q[n], bv[n])
                s.lf[k][j] = acc
        return s.lf[k]

    def parse(s, term):
        """validate a term for this case; returns a normalised description"""
        key = json.dumps(term)
        if key in s.cache: return s.cache[key]
        k = term[0] if type(term) is list and term else None
        T = lambda x: tuple(x) if type(x) is list and len(x) == 3 and all(type(v) is int for v in x) and list(x) == sorted(set(x)) and 0 <= x[0] and x[2] <= 5 else None
        if k == 'L':
            if len(term) != 3: raise Bad('bad L term')
            rows = []
            for r in term[1:3]:
                if type(r) is not list or len(r) != 3 or r[0] not in (1, -1): raise Bad('bad row')
                a, b = T(r[1]), T(r[2])
                if a is None or b is None or (r[0], *sorted((a, b))) not in s.lin: raise Bad('L: not a row of the case')
                rows.append((r[0], *sorted((a, b))))
            out = ('L', tuple(rows))
        elif k in ('D', 'N'):
            if len(term) != 3: raise Bad('bad D/N term')
            P, R = T(term[1]), T(term[2])
            if P is None or R is None or P == R: raise Bad('bad point pair')
            sh = tuple(sorted(set(P) & set(R)))
            if k == 'D' and not ((len(sh) == 2 and sh in s.cross) or (P in s.inside and R in s.inside)): raise Bad('D term not valid')
            if k == 'N' and not (len(sh) == 2 and sh in s.non): raise Bad('N term not valid')
            out = (k, P, R)
        elif k == 'A':
            if len(term) != 5 or term[1] not in (1, 2): raise Bad('bad A term')
            try: (x, cx), (p, cp), (r, cr) = [(T(v[0]), v[1]) for v in term[2:5]]
            except (TypeError, ValueError, IndexError): raise Bad('bad A term')
            if (x, cx, p, cp, r, cr) not in s.arcs: raise Bad('A term not valid')
            out = ('A', term[1], x, cx, p, cp, r, cr)
        elif k == 'S':
            if len(term) != 2 or type(term[1]) is not list or len(term[1]) != 10 or any(type(z) is not int for z in term[1]) or not any(term[1]): raise Bad('bad S term')
            out = ('S', tuple(term[1]))
        else: raise Bad(f'term kind {k} not accepted by this checker')
        s.cache[key] = out; return out

    def factors(s, t):
        """the term as a sum of products of two linear forms on V0: [(coefficient, form1, form2)], forms given as (a, b) or ('z', z)"""
        k = t[0]
        if k == 'L': (s1, a1, b1), (s2, a2, b2) = t[1]; return [(s1 * s2, (a1, b1), (a2, b2))]
        if k in ('D', 'N'):
            _, P, R = t; f = 1 if k == 'D' else -1; return [(f, (P, R), (P, R)), (-f, (P, P), (R, R))]
        if k == 'A':
            _, w, x, cx, p, cp, r, cr = t
            if w == 1: sg = cx * cp; return [(sg, (p, r), (x, r)), (-sg, (r, r), (x, p))]
            sg = cx * cr; return [(sg, (p, r), (x, p)), (-sg, (p, p), (x, r))]
        if k == 'S': return [(1, ('z', t[1]), ('z', t[1]))]

    def formvec(s, f):
        if f[0] == 'z':
            z = f[1]; return [{(0, 0, 0, 0): sum(z[n] * bv[n] for n in range(10))} if sum(z[n] * bv[n] for n in range(10)) else {} for bv in s.B]
        return s.lform(*f)

    def strict(s, t): return t[0] in ('L', 'D', 'N', 'A')

    def tcontent(s, t, ch, cache):
        """contents of the term in the chart ch, or None if it vanishes identically on V0"""
        key = (t, ch.key)
        if key in cache: return cache[key]
        fs = s.factors(t)
        if len(fs) == 1:
            _, f1, f2 = fs[0]; c1 = s.fcontent(f1, ch, cache); c2 = s.fcontent(f2, ch, cache)
            out = None if c1 is None or c2 is None else (tuple(a + b for a, b in zip(c1[0], c2[0])), tuple(a + b for a, b in zip(c1[1], c2[1])))
        else:
            if t not in s.qcache: s.qcache[t] = s.quadform(fs)
            out = ch.forms_content(s.qcache[t])
        cache[key] = out; return out

    def fcontent(s, f, ch, cache):
        key = ('f', f, ch.key)
        if key not in cache: cache[key] = ch.forms_content(s.formvec(f))
        return cache[key]

    def quadform(s, fs):
        """coefficient polynomials (in g) of a quadratic form on V0 given as sum c (form1)(form2)"""
        ent = {}
        for c, f1, f2 in fs:
            u, w = s.formvec(f1), s.formvec(f2)
            for i in range(s.d):
                for j in range(s.d):
                    if u[i] and w[j]:
                        k = (min(i, j), max(i, j)); ent[k] = FR.padd(ent.get(k, {}), FR.pmul(u[i], w[j]), c)
        return [p for p in ent.values() if p]


# ---------------------------------------------------------------- one case, one leaf region: random evaluation of the identity
class Evaluator:
    def __init__(s, TS, p):
        s.TS = TS; s.p = p

    def setup(s, ch, v):
        """values of the linear forms at the point v (final coordinates) and a random r in V0"""
        p = s.p; x = ch.point(v, p); g = ch.gaps(x, p)
        X = {t: [FR.peval(pp, g) % p for pp in s.TS.F.X[t]] for t in FR.TRI}
        r = [RNG.randrange(p) for _ in range(s.TS.d)]
        q = [sum(r[j] * s.TS.B[j][n] for j in range(s.TS.d)) % p for n in range(10)]
        Q = [[0] * 4 for _ in range(4)]
        for n, (a, b) in enumerate(PAIRS): Q[a][b] = Q[b][a] = q[n]
        s.X, s.Q, s.q, s.x, s.v = X, Q, q, x, v; s.lv = {}
        return x

    def fval(s, f):
        if f[0] == 'z': return sum(z * qn for z, qn in zip(f[1], s.q)) % s.p
        k = f
        if k not in s.lv:
            a, b = k; Xa, Xb = s.X[a], s.X[b]; s.lv[k] = sum(Xa[i] * s.Q[i][j] * Xb[j] for i in range(4) for j in range(4)) % s.p
        return s.lv[k]

    def tval(s, t, cont):
        p = s.p; val = 0
        for c, f1, f2 in s.TS.factors(t): val += c * s.fval(f1) * s.fval(f2)
        cx, cv = cont
        mono = pow(s.x[0], cx[0], p) * pow(s.x[1], cx[1], p) * pow(s.x[2], cx[2], p) * pow(s.v[0], cv[0], p) * pow(s.v[1], cv[1], p) * pow(s.v[2], cv[2], p) % p
        return val * pow(mono, -1, p) % p


def num(c, nums):
    if type(c) is str and c[:1] == '#': c = nums[int(c[1:])]
    try: v = Fraction(c)
    except (ValueError, ZeroDivisionError, TypeError): raise Bad('bad coefficient')
    return v


def box_identity(TS, ch, lo, hi, cert, nums, cache, stats):
    """the identity of a box; raises Bad if it is not valid"""
    if type(cert) is not list or not cert: raise Bad('bad certificate')
    ents = []; has_strict = False
    for e in cert:
        if type(e) is not list or len(e) != 4: raise Bad('bad entry')
        term, beta, k, c = e; c = num(c, nums)
        if c <= 0 or type(beta) is not list or type(k) is not list or len(beta) != 3 or len(k) != 3 or any(type(z) is not int for z in beta + k) or any(not 0 <= b_ <= k_ for b_, k_ in zip(beta, k)): raise Bad('bad multiplier')
        t = TS.parse(term); cont = TS.tcontent(t, ch, cache)
        if cont is None:
            if TS.strict(t): stats['strict term vanishing on V0'] = stats.get('strict term vanishing on V0', 0) + 1
            raise Bad('a term vanishes identically on V0')
        has_strict |= TS.strict(t); ents.append((t, cont, tuple(beta), tuple(k), c))
    if not has_strict: raise Bad('no strict term')
    den = 1
    for *_, c in ents: den = lcm(den, c.denominator)
    for p in PRIMES[:2]:
        ev = Evaluator(TS, p)
        for _ in range(2):
            while True:
                y = [RNG.randrange(1, p) for _ in range(3)]
                v = [(Fraction(l) + (Fraction(h) - Fraction(l)) * yy) for l, h, yy in zip(lo, hi, y)]
                v = [x.numerator * pow(x.denominator, -1, p) % p for x in v]
                if all(v):
                    x = ev.setup(ch, v)
                    if all(x): break
            tv = {}; tot = 0; K = max(max(k) for *_, k, _ in ents) + 1
            yp = [[pow(y[j], e, p) for e in range(K)] for j in range(3)]; op = [[pow(1 - y[j], e, p) for e in range(K)] for j in range(3)]
            for t, cont, beta, k, c in ents:
                if t not in tv: tv[t] = ev.tval(t, cont)
                b = yp[0][beta[0]] * op[0][k[0] - beta[0]] % p * yp[1][beta[1]] % p * op[1][k[1] - beta[1]] % p * yp[2][beta[2]] % p * op[2][k[2] - beta[2]] % p
                tot = (tot + (c.numerator * (den // c.denominator)) % p * b % p * tv[t]) % p
            if tot: raise Bad('identity fails (random evaluation)')
    stats['identities'] = stats.get('identities', 0) + 1; stats['entries'] = stats.get('entries', 0) + len(ents)


# ---------------------------------------------------------------- charts, trees, tilings
def chart_E(par):
    if type(par) is not list or len(par) != 4 or any(type(x) is not int for x in par) or sorted(par)[0] != -1 or sorted(par)[1] < 0 or max(par) > 3: raise Bad('bad chart')
    root = par.index(-1); nodes = [a for a in range(4) if a != root]; E = []
    for a in range(4):
        path = []; b = a
        while b != root:
            if b in path: raise Bad('cycle in a chart')
            path.append(b); b = par[b]
        E.append([int(x in path) for x in nodes])
    return E


def charts_cover(pars):
    for perm in itertools.permutations(range(4)):
        rank = {a: r for r, a in enumerate(perm)}
        if not any(all(rank[a] < rank[par[a]] for a in range(4) if par[a] != -1) for par in pars): return False
    return True


def tiles(boxes, rlo, rhi):
    vol = 0
    for n, (l, h) in enumerate(boxes):
        if len(l) != 3 or len(h) != 3 or not all(a <= x < y <= b for x, y, a, b in zip(l, h, rlo, rhi)): return False
        vol += (h[0] - l[0]) * (h[1] - l[1]) * (h[2] - l[2])
        for l2, h2 in boxes[:n]:
            if all(max(x, x2) < min(y, y2) for x, y, x2, y2 in zip(l, h, l2, h2)): return False
    return vol == (rhi[0] - rlo[0]) * (rhi[1] - rlo[1]) * (rhi[2] - rlo[2])


def matmul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def EA(E, A): return [[sum(E[g][j] * A[j][k] for j in range(3)) for k in range(3)] for g in range(4)]


def split_A(s_, l_):
    A = [[int(j == k) for k in range(3)] for j in range(3)]; A[s_][l_] = 1; return A


def boxes_of(node):
    try: return [([Fraction(x) for x in q['lo']], [Fraction(x) for x in q['hi']], q['cert']) for q in node['boxes']]
    except (KeyError, TypeError, ValueError, ZeroDivisionError): raise Bad('bad box')


def tree_mono(TS, E, rlo, rhi, node, A, depth, nums, cache, stats):
    """a region of a monomial chart (x = y^A) refuted through a tree: split, cut, boxes, flip"""
    if depth > 24 or type(node) is not dict: raise Bad('bad node')
    if 'split' in node:
        a, b = node['split']; ch = node['children']
        if not (a in (0, 1, 2) and b in (0, 1, 2) and a != b) or len(ch) != 2 or not (rlo[a] == 0 and rlo[b] == 0 and rhi[a] == rhi[b]): raise Bad('bad split')
        for (s_, l_), c_ in zip(((a, b), (b, a)), ch):
            h2 = list(rhi); h2[s_] = Fraction(1); tree_mono(TS, E, list(rlo), h2, c_, matmul(A, split_A(s_, l_)), depth + 1, nums, cache, stats)
        return
    if 'cut' in node:
        a = int(node['cut'][0]); c = Fraction(node['cut'][1]); ch = node['children']
        if a not in (0, 1, 2) or not rlo[a] < c < rhi[a] or len(ch) != 2: raise Bad('bad cut')
        h0 = list(rhi); h0[a] = c; l1 = list(rlo); l1[a] = c
        tree_mono(TS, E, list(rlo), h0, ch[0], A, depth + 1, nums, cache, stats); tree_mono(TS, E, l1, list(rhi), ch[1], A, depth + 1, nums, cache, stats); return
    if 'flip' in node:
        tree_flip(TS, EA(E, A), ident(), list(rlo), list(rhi), node, depth, nums, cache, stats); return
    if 'boxes' in node:
        bx = boxes_of(node)
        if not tiles([(l, h) for l, h, _ in bx], rlo, rhi): raise Bad('boxes do not tile the region')
        ch = Chart(EA(E, A))
        for l, h, cert in bx: box_identity(TS, ch, l, h, cert, nums, cache, stats)
        return
    raise Bad('unknown node')


def compose_list(X, Y):
    """X(Y(v)): X polynomials in w, w = Y(v)"""
    ch = Chart([[0, 0, 0]] * 4, Y, True); return [ch.compose(p) for p in X]


def tree_flip(TS, E, X, rlo, rhi, node, depth, nums, cache, stats):
    """coordinates w with x = X(w) (polynomials), gaps g = x^E"""
    if depth > 24 or type(node) is not dict: raise Bad('bad node')
    if min(rlo) < 0: raise Bad('region outside the positive octant')
    if 'flip' in node:
        b = int(node['flip']); ch = node['children']
        if b not in (0, 1, 2) or len(ch) != 1 or rhi[b] > 1: raise Bad('bad flip')
        Y = ident(); Y[b] = {(0, 0, 0): 1, tuple(int(j == b) for j in range(3)): -1}
        l2 = list(rlo); h2 = list(rhi); l2[b] = 1 - rhi[b]; h2[b] = 1 - rlo[b]
        tree_flip(TS, E, compose_list(X, Y), l2, h2, ch[0], depth + 1, nums, cache, stats); return
    if 'split' in node:
        a, b = node['split']; ch = node['children']
        if not (a in (0, 1, 2) and b in (0, 1, 2) and a != b) or len(ch) != 2 or not (rlo[a] == 0 and rlo[b] == 0 and rhi[a] == rhi[b]): raise Bad('bad split')
        for (s_, l_), c_ in zip(((a, b), (b, a)), ch):
            Z = ident(); Z[s_] = {tuple(int(j == s_) + int(j == l_) for j in range(3)): 1}; h2 = list(rhi); h2[s_] = Fraction(1)
            tree_flip(TS, E, compose_list(X, Z), list(rlo), h2, c_, depth + 1, nums, cache, stats)
        return
    if 'cut' in node:
        a = int(node['cut'][0]); c = Fraction(node['cut'][1]); ch = node['children']
        if a not in (0, 1, 2) or not rlo[a] < c < rhi[a] or len(ch) != 2: raise Bad('bad cut')
        h0 = list(rhi); h0[a] = c; l1 = list(rlo); l1[a] = c
        tree_flip(TS, E, X, list(rlo), h0, ch[0], depth + 1, nums, cache, stats); tree_flip(TS, E, X, l1, list(rhi), ch[1], depth + 1, nums, cache, stats); return
    if 'boxes' in node:
        bx = boxes_of(node)
        if not tiles([(l, h) for l, h, _ in bx], rlo, rhi): raise Bad('boxes do not tile the region')
        ch = Chart(E, X, True)
        for l, h, cert in bx: box_identity(TS, ch, l, h, cert, nums, cache, stats)
        return
    raise Bad('unknown node')


def chart_refute(TS, tree, nums, cache, stats):
    """one of the 14 charts of a case (a lazily decoded tree {'par', 'boxes'})"""
    E = chart_E(tree.get('par'))
    try: bx = [([Fraction(x) for x in b['lo']], [Fraction(x) for x in b['hi']], b['cert']) for b in tree['boxes']]
    except (KeyError, TypeError, ValueError, ZeroDivisionError): raise Bad('bad box')
    if not tiles([(l, h) for l, h, _ in bx], [0, 0, 0], [1, 1, 1]): raise Bad('boxes do not tile the cube')
    for l, h, cert in bx:
        if type(cert) is dict and set(cert) == {'tree'}: tree_mono(TS, E, l, h, cert['tree'], [[int(i == j) for j in range(3)] for i in range(3)], 0, nums, cache, stats)
        elif type(cert) is list: box_identity(TS, Chart(E), l, h, cert, nums, cache, stats)
        else: raise Bad('box certificate of a kind not accepted by this checker')
    return tree['par']


def cone_split(M):
    """the two halves of the bisection of the longest edge (as in the file format; a different choice would also be sound)"""
    cols = [[M[i][j] for i in range(4)] for j in range(4)]; nrm = [[Fraction(x, sum(c)) for x in c] for c in cols]
    a, b = max(itertools.combinations(range(4), 2), key=lambda ab: sum((x - y) ** 2 for x, y in zip(nrm[ab[0]], nrm[ab[1]])))
    sa, sb = sum(cols[a]), sum(cols[b]); mid = [x * sb + y * sa for x, y in zip(cols[a], cols[b])]; g = 0
    for x in mid: g = gcd(g, x)
    mid = [x // g for x in mid]; out = []
    for r in (a, b):
        c2 = [list(c) for c in cols]; c2[r] = mid; out.append(tuple(tuple(c2[j][i] for j in range(4)) for i in range(4)))
    return out


def covered(M, have, depth=0):
    if M in have: return True
    if depth > 40: return False
    return all(covered(c, have, depth + 1) for c in cone_split(M))


def cone_identity(TS, cone, nums, stats):
    M = cone['M']
    if len(M) != 4 or any(len(r) != 4 or any(type(x) is not int or x < 0 for x in r) for r in M): raise Bad('bad cone')
    ents = []; has_strict = False
    for term, mu, c in cone['cert']:
        c = num(c, nums)
        if c <= 0 or len(mu) != 4 or any(type(e) is not int or e < 0 for e in mu): raise Bad('bad multiplier')
        t = TS.parse(term); has_strict |= TS.strict(t); ents.append((t, tuple(mu), c))
    if not has_strict: raise Bad('no strict term')
    den = 1
    for *_, c in ents: den = lcm(den, c.denominator)
    for p in PRIMES[:2]:
        for _ in range(2):
            u = [RNG.randrange(1, p) for _ in range(4)]; g = [sum(M[i][j] * u[j] for j in range(4)) % p for i in range(4)]
            ev = Evaluator(TS, p); X = {t: [FR.peval(pp, g) % p for pp in TS.F.X[t]] for t in FR.TRI}
            r = [RNG.randrange(p) for _ in range(TS.d)]; q = [sum(r[j] * TS.B[j][n] for j in range(TS.d)) % p for n in range(10)]
            Q = [[0] * 4 for _ in range(4)]
            for n, (a, b) in enumerate(PAIRS): Q[a][b] = Q[b][a] = q[n]
            ev.X, ev.Q, ev.q, ev.x, ev.v, ev.lv = X, Q, q, [1, 1, 1], [1, 1, 1], {}
            tot = 0
            for t, mu, c in ents:
                val = ev.tval(t, ((0, 0, 0), (0, 0, 0))); m = 1
                for j in range(4): m = m * pow(u[j], mu[j], p) % p
                tot = (tot + (c.numerator * (den // c.denominator)) % p * m % p * val) % p
            if tot: raise Bad('cone identity fails (random evaluation)')
    stats['identities'] = stats.get('identities', 0) + 1; stats['entries'] = stats.get('entries', 0) + len(ents)
    return tuple(tuple(r) for r in M)


# ---------------------------------------------------------------- equations of a run
def triple_point_const(p, t):
    """the triple point of the circles t in the gauge p (planes 0..4 constant), exact integers"""
    H = [[int(i == j) for j in range(4)] for i in range(4)] + [[1] * 4]; rows = [H[p[x]] for x in sorted(t, key=lambda x: p[x])]
    one = {(0, 0, 0, 0): 1}; X = FR.cofactor([[one if v else {} for v in r] for r in rows])
    return [x.get((0, 0, 0, 0), 0) for x in X]


def qrow(a, b): return [a[i] * b[j] if i == j else a[i] * b[j] + a[j] * b[i] for i, j in PAIRS]


def nullspace(L):
    """integer basis of {q : l q = 0 for all rows l}; None if the rows are dependent"""
    R = [list(map(Fraction, l)) for l in L]; piv = []
    for a in range(len(R)):
        j = next((j for j in range(10) if R[a][j] and j not in piv), None)
        if j is None: return None
        piv.append(j); R[a] = [v / R[a][j] for v in R[a]]
        for b in range(len(R)):
            if b != a and R[b][j]: f = R[b][j]; R[b] = [v - f * w for v, w in zip(R[b], R[a])]
    B = []
    for f in (j for j in range(10) if j not in piv):
        v = [Fraction(0)] * 10; v[f] = Fraction(1)
        for a, j in enumerate(piv): v[j] = -R[a][f]
        m = 1
        for x in v: m = lcm(m, x.denominator)
        B.append([int(x * m) for x in v])
    for l in L: assert all(sum(x * y for x, y in zip(l, b)) == 0 for b in B)
    return B


def run_equations(p, c, T1, T2, ev):
    used = set(T1) | set(T2) | (set(ev[1]) if ev else set())
    if any(p[x] == 5 for x in used): raise Bad('a circle of the equations is plane 5')
    L = [qrow(triple_point_const(p, T1), triple_point_const(p, T1)), qrow(triple_point_const(p, T2), triple_point_const(p, T2))]
    if ev and ev[0] == 'tri': X3 = triple_point_const(p, ev[1]); L.append(qrow(X3, X3))
    if ev and ev[0] == 'tan':
        T, y = ev[1], ev[2]; z = next(z for z in range(6) if z not in T and p[z] != 5)
        L.append(qrow(triple_point_const(p, T), triple_point_const(p, (c, y, z))))
    B = nullspace(L)
    if B is None or len(B) != 10 - len(L): raise Bad('dependent equations')
    return B


# ---------------------------------------------------------------- one gauge: keys refuted
def gauge_refute(A, p, cases_skel, B, verify_entry, log):
    """my cases of the gauge; a key is refuted when every case with this key is refuted by some entry with the same order and tau.
    verify_entry(entry_index, order, cs) -> True/False (False also when the terms are not valid for the case)"""
    mine = CS.enumerate_cases(A, p); keys = {}
    by = {}
    for n, d in enumerate(cases_skel): by.setdefault((tuple(d['order']), tuple(d['tau'])), []).append(n)
    for order, tau, ch, cs in mine:
        ok = any(verify_entry(n, order, cs) for n in by.get((tuple(order), tuple(tau)), []))
        keys[cs['key']] = keys.get(cs['key'], True) and ok
    return keys, mine


# ---------------------------------------------------------------- the whole file
def verify(i, fn, log):
    t = jstream.load_gz(fn)
    skel, _ = jstream.walk(t, lambda pth: _lazy(pth), lambda pth, v: None)
    if skel.get('id') != i or skel.get('class') != 'collapse': return False, 'header'
    nums = skel.get('nums') or []; c, s = skel.get('c'), skel.get('s')
    if c not in range(6) or s not in (0, 1): return False, 'bad header'
    code = arr.read_codes(DATA, [i])[i]; AR = arr.Arrangement(code); A = AR.cxs(); col = CE.Col(AR)
    err = col.admissible(c, s)
    if err: return False, 'side not admissible: ' + err
    groups = []                                    # (kind, index, perm, basis, T1, T2, ev)
    for n, part in enumerate(skel['parts']): groups.append(('part', n, part.get('perm') or list(range(6)), [[int(a == b) for a in range(10)] for b in range(10)], None, None, None))
    for n, r in enumerate(skel['runs']):
        p = r['perm']; T1, T2 = tuple(r['T'][0]), tuple(r['T'][1]); ev = None if r['ev'] is None else (r['ev'][0], tuple(r['ev'][1]), *r['ev'][2:])
        ok = sorted(p) == list(range(6)) and all(len(x) == 3 and list(x) == sorted(set(x)) and c in x for x in (T1, T2) + ((ev[1],) if ev else ())) and T1 != T2
        if ev and not ((len(ev) == 2 and ev[0] == 'tri' and ev[1] not in (T1, T2)) or (len(ev) == 3 and ev[0] == 'tan' and ev[1] in (T1, T2) and ev[2] in ev[1] and ev[2] != c)): ok = False
        if not ok: log(f'  run {n}: refused (bad triangles or event)'); groups.append(None); continue
        try: B = run_equations(p, c, T1, T2, ev)
        except Bad as e: log(f'  run {n}: refused ({e})'); groups.append(None); continue
        groups.append(('run', n, p, B, T1, T2, ev))
    # my cases per group, and the candidate cases of every entry
    state = {}
    for g in groups:
        if g is None: continue
        kind, n, p, B, *_ = g; mine = CS.enumerate_cases(A, p); ent = skel['parts' if kind == 'part' else 'runs'][n]['cases']
        cand = {}
        for e_i, d in enumerate(ent):
            cand[e_i] = [m for m, (order, tau, ch, cs) in enumerate(mine) if tuple(order) == tuple(d['order']) and tuple(tau) == tuple(d['tau'])]
        state[(kind, n)] = {'mine': mine, 'cand': cand, 'ok': {(e_i, m): True for e_i in cand for m in cand[e_i]}, 'pars': {}, 'cones': {},
                            'TS': {m: None for m in range(len(mine))}, 'B': B, 'cache': {}}
    stats = {}
    def cb(pth, v):
        kind = 'part' if pth[0] == 'parts' else 'run'; n, e_i = pth[1], pth[3]; S = state.get((kind, n))
        if S is None: return
        for m in S['cand'][e_i]:
            if not S['ok'][(e_i, m)]: continue
            if S['TS'][m] is None: order, tau, ch, cs = S['mine'][m]; S['TS'][m] = TermSet(order, cs, S['B'])
            try:
                if pth[4] == 'trees': S['pars'].setdefault((e_i, m), []).append(chart_refute(S['TS'][m], v, nums, S['TS'][m].ccache, stats))      # contents depend on the case (its order): one cache per case
                else:
                    for cone in v: S['cones'].setdefault((e_i, m), set()).add(cone_identity(S['TS'][m], cone, nums, stats))
            except (Bad, KeyError, TypeError, ValueError, IndexError) as ex:
                S['ok'][(e_i, m)] = False; log(f'  {kind} {n} entry {e_i} my case {m}: {type(ex).__name__} {ex}')
        gc.collect()
    jstream.walk(t, lambda pth: _lazy(pth), cb); del t
    # an entry refutes a case if all its charts passed and cover the chamber (or its cones cover it)
    keys_of = {}
    for (kind, n), S in state.items():
        refuted = set()
        for (e_i, m), ok in S['ok'].items():
            if not ok: continue
            pars = S['pars'].get((e_i, m)); cones = S['cones'].get((e_i, m))
            if pars is not None and len(pars) and charts_cover(pars): refuted.add(m)
            elif cones is not None and covered(tuple(tuple(int(i == j) for j in range(4)) for i in range(4)), cones): refuted.add(m)
        keys = {}
        for m, (order, tau, ch, cs) in enumerate(S['mine']): keys[cs['key']] = keys.get(cs['key'], True) and m in refuted
        keys_of[(kind, n)] = keys
        log(f'  {kind} {n}: {len(S["mine"])} cases, {len(refuted)} refuted; keys refuted {sum(keys.values())} of {len(keys)}')
    allkeys = set()
    for (kind, n), keys in keys_of.items(): allkeys |= set(keys)
    if not allkeys:                                   # no group: use the identity gauge
        allkeys = {cs['key'] for *_, cs in CS.enumerate_cases(A, list(range(6)))}
    ordinary = [keys for (kind, n), keys in keys_of.items() if kind == 'part']
    left = [k for k in allkeys if not any(keys.get(k, True) for keys in ordinary)]
    runs = {}
    for g in groups:
        if g is None or g[0] != 'run': continue
        _, n, p, B, T1, T2, ev = g; runs.setdefault((frozenset((T1, T2)), ev), []).append(keys_of[('run', n)])
    out = lambda pr, ev, k: any(keys.get(k, True) for keys in runs.get((pr, ev), []))
    pairs = col.pairs(c, s); log(f'  c {c} s {s}: {len(pairs)} pairs, {len(left)} keys left after the ordinary parts, stats {stats}')
    for T1, T2 in pairs:
        pr = frozenset((T1['circles'], T2['circles'])); dirs = col.events(c, s, T1, T2)
        if T1['circles'] == T2['circles']:
            if left: return False, f'pair with the same circles {T1["circles"]} and open keys'
            continue
        if all(out(pr, None, k) for k in left): continue
        if not any(all(out(pr, None, k) or out(pr, e, k) for k in left for e in d) for d in dirs):
            return False, f'pair {T1["circles"]} {T2["circles"]} not refuted (events {dirs})'
    return True, f'{len(pairs)} pairs, {len(left)} open keys, {stats.get("identities", 0)} identities, {stats.get("entries", 0)} entries'


def _lazy(pth):
    return (len(pth) == 6 and pth[0] in ('runs', 'parts') and pth[2] == 'cases' and pth[4] == 'trees') or (len(pth) == 5 and pth[0] in ('runs', 'parts') and pth[2] == 'cases' and pth[4] == 'cones')


if __name__ == '__main__':
    ids = [int(l.split()[1] if len(l.split()) > 1 else l) for l in sys.stdin if l.strip()]; good = 0
    for i in ids:
        t0 = time.time()
        try: ok, why = verify(i, f'{CERTDIR}/{i}.json.gz', lambda x: print(x, file=sys.stderr, flush=True))
        except Exception as e:
            import traceback; traceback.print_exc(); ok, why = False, f'{type(e).__name__}: {e}'
        print(i, 'CONFIRMED' if ok else 'NOT CONFIRMED', why, f'{time.time() - t0:.0f}s', flush=True); good += ok
    print('colchk:', good, 'of', len(ids), 'confirmed', file=sys.stderr)
