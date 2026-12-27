"""posit.py: a checker for proofs that polynomial inequalities f1 > 0, f2 > 0, .. have no common solution in positive variables.
closed(vars, rows, cert): rows = polynomials as {exponents: coefficient}, cert = {"vars", "square", "polys", "lemmas"};  raises Wrong if the proof has an error.

1. Literals.  Every polynomial is written as c * product of f^e (flint finds the factors, the product is tested here).  Factors whose coefficients all have one sign have this sign, even powers do not matter.
   So p > 0 means  g * f1 * .. * fk > 0,  the literal (g, {numbers of f1 .. fk}).  A fact is a literal or a clause (one of several alternatives, each a set of literals that hold together).
   All of this, and the steps below, may fail at points where one of finitely many nonzero polynomials is 0.  Therefore a proof shows:  the solutions of the facts U lie in finitely many zero sets.
   The solutions of U are an open set (all inequalities are strict), and zero sets of nonzero polynomials have no inner points, so U has no solution at all.  Such a U is a lemma, and lemmas can be used in the proofs after them.
2. Steps without a choice (settle).  Known signs are put into the other facts.  An alternative with a false literal goes;  a clause without alternatives is a contradiction;  literals that all alternatives have in common hold.
   If all facts of a lemma hold, it is a contradiction;  if all but one hold and this one is a literal, its opposite holds.
   Every state speaks about one point (all coordinates of it), so a fact stays true after its variable is gone ("elim" in 3):  the state remembers it (old, up), but only for this use of the lemmas.
3. The tree of a lemma:  0 = the steps without a choice give a contradiction;  ["split", f, A, B] = A for f > 0, B for f < 0;
   ["add", [[f, b, x, e, end], ..], A]: b = n + d X with X = x^e;  z f + w X^j b > 0 is a new fact, where z = +-d and w = +-(highest coefficient of f), j = its power - 1 (end = 1), or z = +-n, w = +-(the constant coefficient), j = 0 (end = 0), and z > 0, w > 0 hold;
   the signs are chosen so that the highest or the constant term cancels.
   ["elim", x, e, J, A]: the variable X = x^e goes.  Every fact f > 0 of degree 1 or 2 in X with known sign of its highest coefficient restricts X;  facts of the kind  a x^d > b  with a, b > 0 are first raised to a power,  a^k x^(dk) > b^k.
   For every pair of such facts in J (and for small ones not in J, and for X > 0) the clauses of pair() follow;  all facts with x are put aside (only the lemmas can use them), A is the tree for the rest.
4. pair().  With f = c0 + c1 X + c2 X^2, D = c1^2 - 4 c0 c2, vertex v = -c1/2c2, zeros r- < r+ (when D > 0), the five kinds are
     L: X > n/d,   U: X < n/d  (d > 0);   R: c2 > 0, f > 0, f' > 0, so X > v, and X > r+ if D > 0;   l: c2 > 0, f > 0, f' < 0, so X < v, and X < r- if D > 0;   b: c2 < 0, f > 0, so D > 0 and X lies between the zeros.
   L U: n/d < n'/d'.
   L l: n/d < X < v, f falls there: f(n/d) > 0 and f'(n/d) < 0.      U R: the mirror image.
   L b: n/d < X;  either n/d >= v, then f falls between v and X, so f(n/d) > f(X) > 0, or n/d < v, then f'(n/d) > 0.      U b: the mirror image.
   R l: (f, g):  v(f) < X < v(g).  If D(f) < 0: g falls between v(f) and X, so g(v(f)) > 0.  If D(f) > 0: r+(f) < X < v(g), so g(r+(f)) > 0 and g'(r+(f)) < 0.
   b l: (f, g):  the lower zero r of f lies below X < v(g):  g(r) > 0 and g'(r) < 0.      b R: the upper zero r of f lies above X > v(g):  g(r) > 0 and g'(r) > 0.
   b b: the lower zero r of f lies below X < upper zero of g:  g(r) > 0 or (r < v(g)) g'(r) > 0;  the same with f and g exchanged.
   The sign at a zero r = (-c1 + s sqrt(D)) / 2c2 of f, for h = h0 + h1 X + h2 X^2:  2 c2^2 h(r) = P + s Q sqrt(D) with P = 2 c2^2 h0 - c1 c2 h1 + (c1^2 - 2 c0 c2) h2 and Q = c2 h1 - c1 h2 (put r^2 = (c1^2 - 2 c0 c2 - s c1 sqrt(D)) / 2c2^2 in).
   P + Q' sqrt(D) > 0 holds exactly if (P > 0, Q' > 0) or (P > 0, P^2 > Q'^2 D) or (Q' > 0, Q'^2 D > P^2)."""
import math, functools
from flint import fmpz_mpoly_ctx, Ordering
SMALL = 40                                                                       # the bound for the pairs that are not in J (it does not matter for the correctness)


class Wrong(Exception): pass


class Pool:
    """the irreducible polynomials with their numbers"""
    def __init__(s, vars): s.ctx = fmpz_mpoly_ctx.get(list(vars), Ordering.lex); s.n = len(vars); s.f = []; s.no = {}; s.lits = {}; s.parts = {}; s.one = s.ctx.constant(1); s.zero = s.ctx.constant(0)
    def poly(s, terms):
        d = {}
        for c, *e in terms:
            e = tuple(map(int, e))
            if len(e) != s.n or min(e, default=0) < 0 or e in d: raise Wrong('terms')
            d[e] = int(c)
        return s.ctx.from_dict(d)
    @staticmethod
    def key(p): return tuple(map(tuple, p.monoms())), tuple(map(int, p.coeffs()))
    @staticmethod
    def one_sign(p):
        c = p.coeffs(); return 1 if all(v > 0 for v in c) else -1 if all(v < 0 for v in c) else 0
    def number(s, q):
        k = s.key(q)
        if k not in s.no: s.no[k] = len(s.f); s.f.append(q)
        return s.no[k]
    def literal(s, p):
        """p > 0 as (sign, numbers), None for p = 0"""
        if len(p) == 0: return None
        if s.one_sign(p): return s.one_sign(p), frozenset()
        k = s.key(p)
        if k not in s.lits:
            c, L = p.factor(); t = s.ctx.constant(c); g = 1 if c > 0 else -1; F = set()
            for q, e in L: t *= q ** int(e)
            if t != p: raise Wrong('factors')
            for q, e in L:
                if int(e) % 2 == 0: continue
                if s.one_sign(q): g *= s.one_sign(q); continue
                if q.leading_coefficient() < 0: q = -q; g = -g
                F ^= {s.number(q)}
            s.lits[k] = g, frozenset(F)
        return s.lits[k]
    def degree(s, n, x): return s.part(n, x)[0]
    def part(s, n, x):
        """(degree, greatest common divisor of the exponents) of x in the polynomial n"""
        if (n, x) not in s.parts: E = [int(m[x]) for m in s.f[n].monoms()]; s.parts[n, x] = max(E), math.gcd(*E)
        return s.parts[n, x]
    def coefficients(s, p, x, e):
        """p = sum c[k] x^(e k)"""
        D = [{} for _ in range(max(int(m[x]) for m in p.monoms()) // e + 1)]
        for m, c in p.to_dict().items():
            m = list(map(int, m)); k, r = divmod(m[x], e)
            if r: raise Wrong('powers')
            m[x] = 0; D[k][tuple(m)] = c
        return [s.ctx.from_dict(d) for d in D]


def neg(l): return -l[0], l[1]


class State:
    """sign: {number: +1 or -1};  prod: literals with several factors;  clause: sets of alternatives;  lemmas: the ones that can be used;
       gone: the variables that are gone;  old: the signs of polynomials with these variables;  up: the state before the last elimination"""
    def __init__(s, P, lemmas, sign=(), prod=(), clause=()): s.P = P; s.lemmas = lemmas; s.sign = dict(sign); s.prod = set(prod); s.clause = set(clause); s.gone = (); s.old = {}; s.up = None
    def copy(s): t = State(s.P, s.lemmas, s.sign, s.prod, s.clause); t.gone = s.gone; t.old = dict(s.old); t.up = s.up; return t
    def reduce(s, l):
        g, F = l; R = []
        for n in F:
            if n in s.sign: g *= s.sign[n]
            else: R.append(n)
        return g, frozenset(R)
    def value(s, l):
        """True, False or None (not known)"""
        l = s.reduce(l)
        if not l[1]: return l[0] > 0
        return True if l in s.prod else False if neg(l) in s.prod else None
    def add(s, l):
        """the fact l;  False: a contradiction"""
        v = s.value(l)
        if v is None:
            g, F = s.reduce(l)
            if len(F) == 1: s.sign[next(iter(F))] = g
            else: s.prod.add((g, F))
        return v is not False
    def put(s, A):
        """the clause A (a set of alternatives)"""
        if len(A) == 1: return all([s.add(l) for l in next(iter(A))])
        s.clause.add(A); return bool(A)
    def holds(s, f):
        """does the fact f (a set of alternatives) hold"""
        if any(all(s.value(l) is True for l in a) for a in f): return True
        return len(f) > 1 and any(all(any(b <= a for b in f) for a in c) for c in s.clause)
    def true(s, l):
        """does the literal l hold, also with the signs that were put aside"""
        g, F = s.reduce(l)
        for n in F:
            if n in s.old: g *= s.old[n]
        F = frozenset(n for n in F if n not in s.old); return (g, F) in s.prod if F else g > 0
    def held(s, f):
        """does the fact f hold, now or before one of the eliminations"""
        return s.holds(f) or s.up is not None and (any(all(s.true(l) for l in a) for a in f) or s.up.held(f))
    def shorten(s, A):
        """the clause A with the known signs"""
        B = set()
        for a in A:
            v = {l: s.value(l) for l in a}
            if any(x is False for x in v.values()): continue
            b = frozenset(s.reduce(l) for l in a if v[l] is None)
            if any(neg(l) in b for l in b): continue
            B.add(b)
        return frozenset(b for b in B if not any(c < b for c in B))
    def settle(s):
        """the steps without a choice;  False: a contradiction"""
        while True:
            new = False; old = s.prod; s.prod = set()
            for l in old:
                n = len(s.sign)
                if not s.add(l): return False
                new |= len(s.sign) > n
            old = s.clause; s.clause = set()
            for A in old:
                A = s.shorten(A)
                if not A: return False
                if frozenset() in A: continue
                I = frozenset.intersection(*A)
                if I:
                    for l in I:
                        if not s.add(l): return False
                    new = True; A = frozenset(a - I for a in A)
                    if frozenset() in A: continue
                s.clause.add(A)
            if new: continue
            for U in s.lemmas:
                open_ = []
                for f in U:
                    if len(f) == 1 and len(a := next(iter(f))) == 1 and len(F := (l := next(iter(a)))[1]) == 1 and (g := s.sign.get(n := next(iter(F)), s.old.get(n))) is not None:
                        if g == l[0]: continue
                        open_ = None; break
                    if not s.held(f):
                        open_.append(f)
                        if len(open_) > 1: break
                if open_ is None or len(open_) > 1: continue
                if not open_: return False
                f, = open_
                if len(f) == 1 and len(a := next(iter(f))) == 1:
                    l = neg(next(iter(a)))
                    if any(s.P.degree(n, x) for n in l[1] for x in s.gone):
                        if len(l[1]) == 1: s.old[next(iter(l[1]))] = l[0]; new = True
                        continue
                    if s.value(l) is None: new = True
                    if not s.add(l): return False
            if not new: return True

    # ------------------------------------------------------------ the elimination
    def form(s, n, x, e):
        """the fact n as a polynomial in X = x^e: its coefficients, lowest first, None if it has no such form of degree 1 or 2"""
        P = s.P; d, g = P.part(n, x); p = P.f[n] * s.sign[n]
        if g % e == 0: return P.coefficients(p, x, e) if d <= 2 * e else None
        if e % g or d != g: return None
        a, b = P.coefficients(p, x, g); k = e // g; u, v = (s.value(P.literal(c)) for c in (a, b))
        if u is None or v is None or u == v or len(a) + len(b) > 2 and (k > 2 or len(a) + len(b) > 4): return None
        return [-(-a) ** k, b ** k] if v else [a ** k, -(-b) ** k]
    def kind(s, c, x, e):
        """the restriction of X by the fact with the coefficients c"""
        t = s.value(s.P.literal(c[-1]))
        if t is None: return None
        if len(c) == 2: return ('L', -c[0], c[1]) if t else ('U', c[0], -c[1])
        if not t: return ('b', c)
        l = s.P.literal(c[1] + 2 * c[2] * s.P.ctx.gen(x) ** e); t = None if l is None else s.value(l)
        return None if t is None else ('R' if t else 'l', c)
    def eliminate(s, x, e, J):
        """the state without x, None: a contradiction"""
        P = s.P; t = State(P, s.lemmas, {n: g for n, g in s.sign.items() if not P.degree(n, x)}, [l for l in s.prod if not any(P.degree(n, x) for n in l[1])], [A for A in s.clause if not any(P.degree(n, x) for a in A for l in a for n in l[1])])
        t.gone = s.gone + (x,); t.old = {**s.old, **{n: g for n, g in s.sign.items() if P.degree(n, x)}}; t.up = s; B = []
        for n in s.sign:
            if not P.degree(n, x): continue
            c = s.form(n, x, e); k = c and s.kind(c, x, e)
            if k: B.append((k, n in J, sum(map(len, c))))
            elif n in J: raise Wrong('a fact of the step has no form')
        L = []; low = ('L', P.zero, P.one)
        for i, (k, j, z) in enumerate(B):
            if j or z <= SMALL:
                if k[0] in 'Ulb': L += pair(low, k)
                if k[0] == 'b': L.append([[disc(k[1])]])
            for h, m, y in B[:i]:
                if j and m or k[0] in 'LU' and h[0] in 'LU' and z * y <= (SMALL if j or m else SMALL // 3): L += pair(k, h)
        for A in L:
            C = set()
            for a in A:
                b = [P.literal(p) for p in a]
                if any(l is None or not l[1] and l[0] < 0 for l in b): continue
                C.add(frozenset(l for l in b if l[1]))
            if frozenset() in C: continue
            if not C or not t.put(frozenset(C)): return None
        return t
    def combine(s, f, b, x, e, end):
        """the polynomial z f + w X^j b > 0 of an "add" step, None if a sign is not known"""
        P = s.P
        if f not in s.sign or b not in s.sign: return None
        F, B = P.f[f] * s.sign[f], P.f[b] * s.sign[b]; c, (n, d) = P.coefficients(F, x, e), P.coefficients(B, x, e); k = len(c) - 1
        z, w, j = (d, c[k], k - 1) if end else (n, c[0], 0); u = s.P.literal(z)
        if u is None or len(w) == 0 or (u := s.value(u)) is None: return None
        z, w = (z, -w) if u else (-z, w)
        if s.value(P.literal(w)) is not True: return None
        p = z * F + w * P.ctx.gen(x) ** (e * j) * B
        if end and len(p) and max(int(m[x]) for m in p.monoms()) >= k * e: raise Wrong('add')
        return p
    # ------------------------------------------------------------ the tree
    def run(s, T):
        """does the tree T close the state"""
        if not s.settle(): return
        if T == 0: raise Wrong('open')
        if T[0] == 'split':
            _, n, A, B = T; g = s.sign.get(n)
            for v, C in ((1, A), (-1, B)):
                if g == -v: continue
                t = s.copy(); t.sign[n] = v; t.run(C)
        elif T[0] == 'add':
            t = s.copy()
            for a in T[1]:
                p = s.combine(*a)
                if p is None: continue
                l = s.P.literal(p)
                if l is None or not t.add(l): return
            t.run(T[2])
        elif T[0] == 'elim':
            _, x, e, J, C = T
            if e < 1: raise Wrong('power')
            t = s.eliminate(x, e, set(J))
            if t is not None: t.run(C)
        else: raise Wrong('step')


def disc(c): return c[1] * c[1] - 4 * c[0] * c[2]
def at(c, n, d): return c[0] * d * d + c[1] * n * d + c[2] * n * n                # f(n/d) times d^2
def slope(c, n, d): return c[1] * d + 2 * c[2] * n                                # f'(n/d) times d


def at_zero(h, c, s):
    """the alternatives for h > 0 at the zero (-c1 + s sqrt(D)) / 2c2 of c, for D > 0"""
    h = list(h) + [0] * (3 - len(h)); P = 2 * c[2] * c[2] * h[0] - c[1] * c[2] * h[1] + (c[1] * c[1] - 2 * c[0] * c[2]) * h[2]; Q = (c[2] * h[1] - c[1] * h[2]) * s
    if len(Q) == 0: return [[P]]
    if len(P) == 0: return [[Q]]
    R = P * P - Q * Q * disc(c); return [[P, Q], [P, R], [Q, -R]] if len(R) else [[P, Q]]


def pair(A, B):
    """the clauses (lists of alternatives, each a list of polynomials > 0) for two restrictions of X"""
    k = A[0] + B[0]
    if k in ('UL', 'lL', 'RU', 'bL', 'bU', 'lR', 'lb', 'Rb'): return pair(B, A)
    if k == 'LU': return [[[B[1] * A[2] - A[1] * B[2]]]]
    if k in ('Ll', 'UR'): g = -1 if k == 'Ll' else 1; c = B[1]; return [[[at(c, *A[1:])]], [[g * slope(c, *A[1:])]]]
    if k in ('Lb', 'Ub'): g = 1 if k == 'Lb' else -1; c = B[1]; return [[[at(c, *A[1:])], [g * slope(c, *A[1:])]]]
    if set(k) & {'L', 'U'} or k in ('RR', 'll'): return []                          # two bounds of the same side
    f, g = A[1], B[1]; dg = [g[1], 2 * g[2]]; mdg = [-q for q in dg]; D = disc(f)
    if k == 'Rl': return [[[f[1] * g[2] - g[1] * f[2]]], [[-D, at(g, -f[1], 2 * f[2])], *at_zero(g, f, 1)], [[-D], *at_zero(mdg, f, 1)]]
    if k == 'bl': return [at_zero(g, f, 1), at_zero(mdg, f, 1)]                   # c2 < 0: s = 1 is the lower zero
    if k == 'bR': return [at_zero(g, f, -1), at_zero(dg, f, -1)]
    if k == 'bb': return [at_zero(g, f, 1) + at_zero(dg, f, 1), at_zero(f, g, 1) + at_zero([f[1], 2 * f[2]], g, 1)]
    raise Wrong(k)


def closed(vars, rows, cert, log=None):
    """the proof cert shows that the rows have no common solution in positive variables: the number of lemmas, else Wrong"""
    used = cert['vars']; q = cert['square']; at_ = [list(vars).index(v) for v in used]
    if type(q) is not int or q < 1 or len(set(at_)) < len(at_): raise Wrong('variables')
    P = Pool(used); no = []
    for t in cert['polys']:
        p = P.poly(t)
        if len(p) == 0 or P.literal(p) not in ((1, frozenset([len(P.f) - 1])),): raise Wrong('a polynomial of the list is not irreducible or occurs twice')
        no.append(len(P.f) - 1)
    lit = lambda l: ((1, -1).index(l[0]) * -2 + 1, frozenset(no[n] for n in l[1])); alt = lambda a: frozenset(map(lit, a))
    def fact(f): return frozenset([alt([[f[2], [f[1]]]])]) if f[0] == 'u' else frozenset([alt([f[1]])]) if f[0] == 'p' else frozenset(map(alt, f[1]))
    def tree(T):
        if T == 0: return 0
        if T[0] == 'split': return ('split', no[T[1]], tree(T[2]), tree(T[3]))
        if T[0] == 'add': return ('add', [(no[f], no[b], x, e, end) for f, b, x, e, end in T[1]], tree(T[2]))
        if T[0] == 'elim': return ('elim', T[1], T[2], [no[n] for n in T[3]], tree(T[4]))
        raise Wrong('step')
    L = []
    for i, (U, T, *use) in enumerate(cert['lemmas']):
        U = [fact(f) for f in U]
        if use and not all(type(j) is int and 0 <= j < i for j in use[0]): raise Wrong(f'lemma {i}: uses a later lemma')
        s = State(P, [L[j] for j in use[0]] if use else L[:])
        try:
            if all([s.put(f) for f in U]): s.run(tree(T))
        except Wrong as e: raise Wrong(f'lemma {i}: {e}')
        L.append(U)
    s = State(P, L)
    for r in rows:
        if any(e and i not in at_ for m in r for i, e in enumerate(m)): continue   # a row with other variables is not used
        l = P.literal(P.ctx.from_dict({tuple(q * int(m[i]) if i < len(m) else 0 for i in at_): int(c) for m, c in r.items()}))
        if l is None or not s.add(l): return len(L)
    if s.settle(): raise Wrong('the lemmas do not close the rows')
    return len(L)


def read(f):
    """(vars, rows) of a text file of the prover"""
    L = open(f).read().split('\n'); V = L[0].split()[1:]; i = 1; R = []
    while i < len(L) and L[i]: k = int(L[i].split()[1]); R.append({tuple(map(int, t[1:])): int(t[0]) for t in map(str.split, L[i + 1:i + 1 + k])}); i += 1 + k
    return V, R


if __name__ == '__main__':
    import sys, json, time
    for a in sys.argv[1:]:
        f, c = a.split(':'); t = time.time()
        try: print(c.split('/')[-1], 'VERIFIED, lemmas:', closed(*read(f), json.load(open(c))), f'{time.time() - t:.1f}s', flush=True)
        except Wrong as e: print(c.split('/')[-1], 'WRONG', e, f'{time.time() - t:.1f}s', flush=True)
