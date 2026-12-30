"""refute.py -- my checker for the proofs that a system of polynomial inequalities has no solution in the open positive orthant (certificates of posit.py).  Written from the description
of the rules in the paper (Section 14.4) and in the certificate format;  the proofs of the rules are in ENDSTATES.tex, Section 3.

Meaning.  Suppose the inequalities of a set U hold at some point of the orthant.  They are strict, so they hold on an open set, and this set contains a point y at which none of the
finitely many nonzero polynomials that occur in the proof is 0.  A `Point` collects statements that are true at this ONE point y.  Every rule adds statements that follow from true ones;
a contradiction shows that y does not exist.  Nothing is ever removed: a variable that was eliminated is only not used for further eliminations (`gone`).

Statements:  literal (s, K): the product of the polynomials with the numbers K has the sign s;   clause: at least one of several sets of literals is true."""
import itertools, math
from flint import fmpz_mpoly_ctx, Ordering


class Refused(Exception): pass


class Pool:
    def __init__(s, names):
        s.ctx = fmpz_mpoly_ctx.get(list(names), Ordering.lex); s.n = len(names); s.polys = []; s.number = {}; s.known = {}; s.info = {}; s.gens = s.ctx.gens(); s.one = s.ctx.constant(1); s.zero = s.ctx.constant(0); s.products = 0
    @staticmethod
    def key(p): return tuple(sorted((tuple(map(int, m)), int(c)) for m, c in p.to_dict().items()))
    @staticmethod
    def definite(p):
        """the common sign of all coefficients, or 0"""
        S = {c > 0 for c in p.coeffs()}; return 0 if len(S) != 1 else 1 if S.pop() else -1
    def literal(s, p):
        """the statement p > 0 as a literal;  None if p is the polynomial 0 (then p > 0 is false)"""
        if p == 0: return None
        d = s.definite(p)
        if d: return d, frozenset()
        k = s.key(p)
        if k in s.known: return s.known[k]
        c, L = p.factor(); t = s.ctx.constant(c); sg = 1 if c > 0 else -1; K = set()
        for f, e in L: t *= f ** int(e)
        if t != p: raise Refused('factorization')
        s.products += 1
        for f, e in L:
            if int(e) % 2 == 0: continue                                                            # f(y) is not 0, so f(y)^2 > 0
            d = s.definite(f)
            if d: sg *= d; continue
            if f.leading_coefficient() < 0: f = -f; sg = -sg
            q = s.key(f)
            if q not in s.number: s.number[q] = len(s.polys); s.polys.append(f)
            K ^= {s.number[q]}
        s.known[k] = sg, frozenset(K); return s.known[k]
    def exps(s, k, x):
        """(largest exponent, gcd of the exponents) of the variable x in the polynomial number k"""
        if (k, x) not in s.info: E = [int(m[x]) for m in s.polys[k].monoms()]; s.info[k, x] = max(E), math.gcd(*E)
        return s.info[k, x]
    def coeffs(s, p, x, e):
        """[c0, c1, ..] with p = sum c_i X^i, X = x^e"""
        D = {}
        for m, c in p.to_dict().items():
            m = list(map(int, m)); i, r = divmod(m[x], e)
            if r: raise Refused('not a polynomial in x^e')
            m[x] = 0; D.setdefault(i, {})[tuple(m)] = c
        return [s.ctx.from_dict(D.get(i, {})) for i in range(max(D, default=0) + 1)]


NOT = lambda l: (-l[0], l[1])


class Contradiction(Exception): pass


class Point:
    def __init__(s, P, lemmas): s.P = P; s.lemmas = lemmas; s.sign = {}; s.prod = {}; s.clauses = set(); s.gone = frozenset()
    def copy(s): t = Point(s.P, s.lemmas); t.sign = dict(s.sign); t.prod = dict(s.prod); t.clauses = set(s.clauses); t.gone = s.gone; return t

    def short(s, l):
        g, K = l; R = []
        for k in K:
            if k in s.sign: g *= s.sign[k]
            else: R.append(k)
        return g, frozenset(R)
    def value(s, l):
        """True / False / None"""
        if l is None: return False
        g, K = s.short(l)
        if not K: return g > 0
        return None if K not in s.prod else s.prod[K] == g
    def add(s, l):
        """the literal l is true"""
        v = s.value(l)
        if v is False: raise Contradiction
        if v is None:
            g, K = s.short(l)
            if len(K) == 1: s.sign[next(iter(K))] = g
            else: s.prod[K] = g
            return True
        return False
    def add_clause(s, C):
        """one of the alternatives in C is true"""
        if not C: raise Contradiction
        if len(C) == 1:
            for l in next(iter(C)): s.add(l)
        else: s.clauses.add(C)
    def given(s, f):
        """is the fact f (a clause) known to be true?"""
        if any(all(s.value(l) is True for l in a) for a in f): return True
        return len(f) > 1 and any(all(any(b <= a for b in f) for a in C) for C in s.clauses)

    def settle(s):
        """all consequences without a choice"""
        while True:
            new = False
            for K, g in list(s.prod.items()):
                if any(k in s.sign for k in K):
                    del s.prod[K]; new |= s.add((g, K))
            for C in list(s.clauses):
                D = set()
                for a in C:
                    v = [(l, s.value(l)) for l in a]
                    if any(x is False for _, x in v): continue
                    b = frozenset(s.short(l) for l, x in v if x is None)
                    if any(NOT(l) in b for l in b): continue
                    D.add(b)
                if D == C: continue
                s.clauses.discard(C)
                if not D: raise Contradiction
                if frozenset() in D: continue
                D = {a for a in D if not any(b < a for b in D)}                                     # an alternative that says more than another one is not needed
                common = frozenset.intersection(*D)
                for l in common: new |= s.add(l)
                D = frozenset(a - common for a in D)
                if frozenset() not in D: s.clauses.add(D)
            if new: continue
            for U in s.lemmas:
                miss = []
                for f in U:
                    if len(f) == 1:
                        a = next(iter(f)); st = [s.value(l) for l in a]
                        if all(x is True for x in st): continue
                        if any(x is False for x in st): miss = None; break
                    elif s.given(f): continue
                    miss.append(f)
                    if len(miss) > 1: break
                if miss is None or len(miss) > 1: continue
                if not miss: raise Contradiction                                                    # all facts of a refuted set are true
                f, = miss
                if len(f) == 1 and len(next(iter(f))) == 1: new |= s.add(NOT(next(iter(next(iter(f))))))      # all but one are true: this one is false
            if not new: return

    # ---- elimination of X = x^e
    def restriction(s, k, x, e):
        """what the statement about the polynomial k says about X = x(y)^e:  ('>', n, d): X > n/d, d > 0;  ('<', n, d): X < n/d, d > 0;
        ('hi', c): c2 > 0, f(X) > 0, f'(X) > 0;  ('lo', c): c2 > 0, f(X) > 0, f'(X) < 0;  ('in', c): c2 < 0, f(X) > 0;   f = c0 + c1 X + c2 X^2"""
        P = s.P; d, g = P.exps(k, x); p = P.polys[k] * s.sign[k]
        if g % e == 0:
            if d > 2 * e: return None
            c = P.coeffs(p, x, e)
        else:
            if e % g or d != g: return None
            a, b = P.coeffs(p, x, g); m = e // g; u, v = s.value(P.literal(a)), s.value(P.literal(b))      # a + b x^g > 0 with signs of a and b that are known and different
            if u is None or v is None or u == v or (len(a) + len(b) > 2 and (m > 2 or len(a) + len(b) > 4)): return None
            c = [-(-a) ** m, b ** m] if v else [a ** m, -(-b) ** m]                                   # b x^g > -a > 0  or  a > -b x^g > 0, raised to the power m
        t = s.value(P.literal(c[-1]))
        if t is None: return None
        if len(c) == 2: return ('>', -c[0], c[1]) if t else ('<', c[0], -c[1])
        if not t: return 'in', c
        w = c[1] + 2 * c[2] * P.gens[x] ** e; u = None if w == 0 else s.value(P.literal(w))
        return None if u is None else ('hi' if u else 'lo', c)

    def eliminate(s, x, e, J, small=40):
        P = s.P; B = []
        for k in list(s.sign):
            if not P.exps(k, x)[0] or any(P.exps(k, z)[0] for z in s.gone): continue
            r = s.restriction(k, x, e)
            if r: size = len(r[1]) + len(r[2]) if r[0] in '<>' else sum(map(len, r[1])); B.append((r, k in J, size))
            elif k in J: raise Refused('a fact of an elimination step gives no restriction')
        out = []; zero = ('>', P.zero, P.one)
        for i, (r, j, z) in enumerate(B):
            if j or z <= small:
                if r[0] in ('<', 'lo', 'in'): out += together(zero, r)
                if r[0] == 'in': out.append([[disc(r[1])]])
            for h, m, y in B[:i]:
                if (j and m) or (r[0] in '<>' and h[0] in '<>' and z * y <= (small if j or m else small // 3)): out += together(r, h)
        s.gone |= {x}
        for A in out:
            C = set()
            for a in A:
                b = [P.literal(p) for p in a]
                if any(l is None or (not l[1] and l[0] < 0) for l in b): continue                    # this alternative is false
                C.add(frozenset(l for l in b if l[1]))
            if frozenset() in C: continue                                                            # an alternative that is always true: nothing new
            s.add_clause(frozenset(C))

    def combine(s, f, b, x, e, top):
        """z F + w X^j G > 0 with F, G > 0 the statements about f and b, G = n + d X, and z, w > 0 such that the highest (top) or the constant coefficient cancels"""
        P = s.P
        if f not in s.sign or b not in s.sign: return None
        F, G = P.polys[f] * s.sign[f], P.polys[b] * s.sign[b]; c = P.coeffs(F, x, e); g = P.coeffs(G, x, e)
        if len(g) != 2: raise Refused('add: not linear')
        n, d = g; k = len(c) - 1
        z, w, j = (d, -c[k], k - 1) if top else (n, -c[0], 0)
        if z == 0 or w == 0 or j < 0: return None
        v = s.value(P.literal(z))
        if v is None: return None
        if not v: z, w = -z, -w
        if s.value(P.literal(z)) is not True or s.value(P.literal(w)) is not True: return None
        return z * F + w * P.gens[x] ** (e * j) * G

    def run(s, T):
        """does the tree T lead to a contradiction in all branches?"""
        try:
            s.settle()
            if T == 0: raise Refused('a branch is open')
            if T[0] == 'split':
                for v, B in ((1, T[2]), (-1, T[3])):
                    if s.sign.get(T[1], v) != v: continue
                    t = s.copy(); t.sign[T[1]] = v; t.run(B)
            elif T[0] == 'add':
                for a in T[1]:
                    p = s.combine(*a)
                    if p is None: continue
                    if p == 0: raise Contradiction
                    s.add(s.P.literal(p))
                s.run(T[2])
            elif T[0] == 'elim': s.eliminate(T[1], T[2], set(T[3])); s.run(T[4])
            else: raise Refused('unknown step')
        except Contradiction: return


# ---- consequences of two restrictions of the same number X
def disc(c): return c[1] * c[1] - 4 * c[0] * c[2]
def val(c, n, d): return c[0] * d * d + c[1] * n * d + c[2] * n * n                                   # d^2 f(n/d)
def der(c, n, d): return c[1] * d + 2 * c[2] * n                                                      # d f'(n/d)


def at_root(h, c, s):
    """alternatives for h(r) > 0, r = (-c1 + s sqrt(D)) / (2 c2) a zero of c, D > 0"""
    h = list(h) + [h[0] * 0] * (3 - len(h)); D = disc(c)
    P = 2 * c[2] ** 2 * h[0] - c[1] * c[2] * h[1] + (c[1] ** 2 - 2 * c[0] * c[2]) * h[2]; Q = (c[2] * h[1] - c[1] * h[2]) * s       # 2 c2^2 h(r) = P + Q sqrt(D)
    if Q == 0: return [[P]]
    if P == 0: return [[Q]]
    R = P * P - Q * Q * D; return [[P, Q]] + ([[P, R], [Q, -R]] if R != 0 else [])


def together(a, b):
    """clauses (lists of alternatives, each a list of polynomials > 0)"""
    order = ['>', '<', 'hi', 'lo', 'in']
    if order.index(a[0]) > order.index(b[0]): a, b = b, a
    k = a[0], b[0]
    if k == ('>', '<'): return [[[b[1] * a[2] - a[1] * b[2]]]]                                       # n/d < X < n'/d'
    if k == ('>', 'lo'): f, n, d = b[1], a[1], a[2]; return [[[val(f, n, d)]], [[-der(f, n, d)]]]       # n/d < X < vertex, f decreases there
    if k == ('<', 'hi'): f, n, d = b[1], a[1], a[2]; return [[[val(f, n, d)]], [[der(f, n, d)]]]        # vertex < X < n/d
    if k == ('>', 'in'): f, n, d = b[1], a[1], a[2]; return [[[val(f, n, d)], [der(f, n, d)]]]          # n/d < X:  n/d >= vertex, then f(n/d) > f(X) > 0, or f'(n/d) > 0
    if k == ('<', 'in'): f, n, d = b[1], a[1], a[2]; return [[[val(f, n, d)], [-der(f, n, d)]]]
    if k == ('hi', 'lo'):                                                                            # vertex of f < X < vertex of g, and the larger zero of f < X if there is one
        f, g = a[1], b[1]; D = disc(f)
        if D == 0: return []
        return [[[f[1] * g[2] - g[1] * f[2]]], [[-D, val(g, -f[1], 2 * f[2])]] + at_root(g, f, 1), [[-D]] + at_root([-g[1], -2 * g[2]], f, 1)]
    if k == ('lo', 'in'): g, f = a[1], b[1]; return [at_root(g, f, 1), at_root([-g[1], -2 * g[2]], f, 1)]   # smaller zero of f (s = 1, because f2 < 0) < X < vertex of g
    if k == ('hi', 'in'): g, f = a[1], b[1]; return [at_root(g, f, -1), at_root([g[1], 2 * g[2]], f, -1)]   # vertex of g < X < larger zero of f
    if k == ('in', 'in'):
        f, g = a[1], b[1]; d = lambda c: [c[1], 2 * c[2]]
        return [at_root(g, f, 1) + at_root(d(g), f, 1), at_root(f, g, 1) + at_root(d(f), g, 1)]          # smaller zero r of f < X:  g(r) > g(X) > 0 or g'(r) > 0
    return []                                                                                        # two bounds from the same side


# ---- the whole proof
def check(names, rows, cert, log=None):
    """rows: {exponents: coefficient} in the variables names, all > 0 for positive variables.  cert shows that this is impossible.  Returns statistics;  Refused if not"""
    V = cert['vars']; q = cert['square']; at = [list(names).index(v) for v in V]
    if type(q) is not int or q < 1 or len(set(at)) != len(at): raise Refused('variables')
    P = Pool(V); no = []
    def poly(T):
        d = {}
        for c, *e in T:
            e = tuple(int(i) for i in e)
            if len(e) != len(V) or min(e, default=0) < 0 or e in d or int(c) == 0: raise Refused('polynomial')
            d[e] = int(c)
        return P.ctx.from_dict(d)
    for T in cert['polys']:
        p = poly(T); l = P.literal(p)
        if l is None or l[0] != 1 or len(l[1]) != 1 or next(iter(l[1])) != len(no): raise Refused('a polynomial of the list is not irreducible, or not normalized, or not new')
        no.append(next(iter(l[1])))
    lit = lambda l: ({1: 1, -1: -1}[l[0]], frozenset(no[k] for k in l[1]))
    def fact(f):
        if f[0] == 'u': return frozenset([frozenset([lit([f[2], [f[1]]])])])
        if f[0] == 'p': return frozenset([frozenset([lit(f[1])])])
        if f[0] == 'c': return frozenset(frozenset(lit(l) for l in a) for a in f[1])
        raise Refused('fact')
    def tree(T):
        if T == 0: return 0
        if T[0] == 'split': return 'split', no[T[1]], tree(T[2]), tree(T[3])
        if T[0] == 'add': return 'add', [(no[f], no[b], x, e, t) for f, b, x, e, t in T[1]], tree(T[2])
        if T[0] == 'elim':
            if not (0 <= T[1] < len(V) and type(T[2]) is int and T[2] >= 1): raise Refused('elim')
            return 'elim', T[1], T[2], [no[k] for k in T[3]], tree(T[4])
        raise Refused('step')
    proved = []
    for i, L in enumerate(cert['lemmas']):
        U = [fact(f) for f in L[0]]; use = proved if len(L) == 2 else [proved[j] for j in L[2] if (type(j) is int and 0 <= j < i) or refuse('uses a later lemma')]
        y = Point(P, list(use))
        try:
            for f in U: y.add_clause(f)
            y.run(tree(L[1]))
        except Contradiction: pass
        except Refused as ex: raise Refused(f'lemma {i}: {ex}')
        proved.append(U)
        if log and i % 100 == 99: log(i + 1)
    y = Point(P, proved); used = 0
    try:
        for r in rows:
            if any(e and i not in at for m in r for i, e in enumerate(m)): continue                  # a row with other variables is left out
            used += 1; y.add_clause(frozenset([frozenset([l])]) if (l := P.literal(P.ctx.from_dict({tuple(q * m[i] for i in at): c for m, c in r.items()}))) and l[1] else true_or_not(l))
        y.settle()
    except Contradiction: return {'lemmas': len(proved), 'rows': used, 'polynomials': len(P.polys), 'factorizations': P.products}
    raise Refused('the lemmas do not refute the rows')


def refuse(t): raise Refused(t)


def true_or_not(l):
    if l is None or l[0] < 0: raise Contradiction
    return frozenset([frozenset()])
