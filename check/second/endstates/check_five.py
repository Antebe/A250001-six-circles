"""check_five.py -- my check of the five end states of fivept.   The states, charts and facts come from arr.py, facts.py, five.py;  the arguments are the ones written out in ENDSTATES.tex, Section 4;
this program checks everything in them that is algebra:  (1) the facts leave exactly one case of signs;  (2) every inequality that the text uses is one of the facts (the same sign for all
positive values of the variables, up to factors with coefficients of one sign);  (3) the identities;  (4) the certificates: a sum of products (positive integer) * (monomial) * (inequalities)
that has no positive coefficient.     usage: check_five.py [ids]     env CERTS5 = directory of the certificates"""
import sys, os, json, gzip, time, functools, itertools
from fractions import Fraction
from flint import fmpz_mpoly_ctx, Ordering
import arr, five
from arr import Bad
HERE = os.path.dirname(os.path.abspath(__file__)); SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; DIR = os.environ.get('CERTS5', SIX + '/proofs/keyflow/fivept')


class Rat:
    """a quotient n / d of polynomials with integer coefficients, reduced"""
    __slots__ = ('n', 'd')
    def __init__(s, n, d=None):
        if d is None: d = n * 0 + 1
        if d == 0: raise Bad('division by 0')
        g = n.gcd(d); s.n, s.d = divmod(n, g)[0], divmod(d, g)[0]
    def to(s, o): return o if isinstance(o, Rat) else Rat(s.n * 0 + o)
    def __add__(s, o): o = s.to(o); return Rat(s.n * o.d + o.n * s.d, s.d * o.d)
    __radd__ = __add__
    def __neg__(s): return Rat(-s.n, s.d)
    def __sub__(s, o): return s + (-s.to(o))
    def __rsub__(s, o): return s.to(o) - s
    def __mul__(s, o): o = s.to(o); return Rat(s.n * o.n, s.d * o.d)
    __rmul__ = __mul__
    def __truediv__(s, o): o = s.to(o); return Rat(s.n * o.d, s.d * o.n)
    def __rtruediv__(s, o): return s.to(o) / s
    def __pow__(s, e): return functools.reduce(lambda x, y: x * y, [s] * e, s.to(1))
    def __eq__(s, o): o = s.to(o); return s.n * o.d == o.n * s.d


def variables(names):
    C = fmpz_mpoly_ctx.get(names.split(), Ordering.degrevlex); return [Rat(x) for x in C.gens()]


def put(p, sub):
    """the polynomial p in the variables of five.py at the values sub (rational functions)"""
    r = None; pw = {}
    def power(n, e):
        if (n, e) not in pw: pw[n, e] = sub[n] if e == 1 else power(n, e - 1) * sub[n]
        return pw[n, e]
    x = next(iter(sub.values())); den = {n: x.to(1) for n in five.NAMES}; deg = dict(zip(five.NAMES, map(int, p.degrees())))
    num = x.n * 0                                                                                    # common denominator: the denominators of the values to the degree of p
    ctxone = x.n * 0 + 1
    for m, c in p.to_dict().items():
        t = ctxone * int(c)
        for n, e in zip(five.NAMES, m):
            e = int(e)
            if deg[n]:
                y = sub[n]
                t = t * y.n ** e * y.d ** (deg[n] - e)
        num += t
    d = ctxone
    for n in five.NAMES:
        if deg[n]: d = d * sub[n].d ** deg[n]
    return Rat(num, d)


def definite(p):
    S = {c > 0 for c in p.coeffs()}; return 0 if len(S) != 1 else 1 if S.pop() else -1


def core(r, known=(), loose=False):
    """a polynomial that has the sign of r for all positive values of the variables (0 where r is 0):  the factors with coefficients of one sign and the factors in known (> 0) are left out"""
    sg = 1; out = r.n * 0 + 1
    for f, w in ((r.n, 1), (r.d, 0)):
        c, L = f.factor(); t = f * 0 + c; sg *= 1 if c > 0 else -1
        for g, e in L: t = t * g ** int(e)
        if t != f: raise Bad('factorization')
        for g, e in L:
            e = int(e)
            if definite(g): sg *= definite(g) ** (e % 2); continue
            if e % 2 == 0:
                if loose or w == 0: raise Bad('a factor with an even exponent that can be 0')
                continue
            if g in known: continue
            if -g in known: sg = -sg; continue
            if w == 0: raise Bad('a denominator without a sign')
            out = out * g
    return out * sg


def core_square_ok(r, known=()):
    """as core, but an even power of a factor may be left out (it is not negative, and the statement is only used for r > 0)"""
    sg = 1; out = r.n * 0 + 1
    for f in (r.n, r.d):
        c, L = f.factor(); sg *= 1 if c > 0 else -1; t = f * 0 + c
        for g, e in L: t = t * g ** int(e)
        if t != f: raise Bad('factorization')
        for g, e in L:
            e = int(e)
            if e % 2 == 0: continue
            if definite(g): sg *= definite(g); continue
            if g in known: continue
            if -g in known: sg = -sg; continue
            out = out * g
    return out * sg


class Case:
    def __init__(s, i):
        ST = json.load(open(HERE + '/data/states.json'))[f'five{i}']; S = arr.State(arr.read_maps()[i], ST['key'], ST['Z'], ST['W']); s.i = i; F = five.polynomials(S, i); L = list(five.cases(i, F))
        if len(L) != 1: raise Bad(f'{len(L)} cases')
        s.signs, s.K0, s.rel, s.polys, s.FF = L[0]; s.F = {f[0]: f for f in F}; s.known = []; s.nfacts = len(F); s.used = {}
        for p in s.polys:                                                                            # 1 - c^2 > 0 is a fact, so -1 < c < 1
            if str(p) in ('c - 1', 'c + 1'): s.K0[s.polys.index(p)] = -1 if str(p) == 'c - 1' else 1
        if any(j not in s.K0 for j in range(len(s.polys))): raise Bad('a polynomial without a sign')
        s.S = S

    def name(s, *n):
        """short names: ('second', x, y, d) = the side of d at the second crossing of x and y"""
        if n[0] == 'second': return ('side', s.S.second(n[1], n[2]), n[3])
        if n[0] == 'side': return ('side', ('Z', n[1]), n[2])
        return n

    def fact(s, *n):
        """the irreducible polynomials (odd exponents) of the fact n with their signs in the case, {number: sign}"""
        n = s.name(*n)
        for m, K, un, sg in s.FF:
            if m == n: return {j: s.K0[j] for j in K}
        raise Bad(f'no fact {n}')

    def row(s, label, n, expr, sub):
        """expr > 0 (a rational function of the new positive variables) is a consequence of the fact n: it has the same sign as a product of some of the irreducible factors of the fact, whose
        signs are known in the case"""
        K = s.fact(*n); V = {j: put(s.polys[j], sub) * v for j, v in K.items()}
        for r in range(1, len(V) + 1):
            for J in itertools.combinations(V, r):
                x = expr
                for j in J: x = x * V[j]
                if core_square_ok(x, s.known) == 1: s.used[label] = (n, [str(s.polys[j]) for j in J]); return
        raise Bad(f'{s.i}: {label} is not the fact {n}')

    def given(s, p, v):
        """the irreducible polynomial p (written as a string) has the sign v in the case"""
        j, = [j for j, q in enumerate(s.polys) if str(q) == p]
        if s.K0[j] != v: raise Bad(f'sign of {p}')

    def signs_ok(s, sub):
        """the substitution gives the parameters the signs of the case"""
        for n, v in s.signs.items():
            if v and core_square_ok(sub[n] * v, s.known) != 1: raise Bad(f'sign of {n}')


def certificate(name, rows, loose=()):
    """the inequalities rows (> 0; the ones in loose >= 0) contradict each other"""
    K = json.load(gzip.open(f'{DIR}/{name}.json.gz')); T = K['terms']; use = sorted({n for t in T for n in t[0]})
    if not T or not set(use) <= set(rows): raise Bad(f'{name}: rows')
    P = {}
    for n in use: P[n] = core(rows[n], loose=True) if n in loose else core_square_ok(rows[n])
    C = next(iter(rows.values())).n.context(); nv = len(C.names()); by = {}; strict = False
    for ns, m, v in T:
        if type(v) is not int or v <= 0 or len(m) != nv or any(type(e) is not int or e < 0 for e in m): raise Bad(f'{name}: term')
        D = by.setdefault(tuple(sorted(ns)), {}); D[tuple(m)] = D.get(tuple(m), 0) + v; strict |= not set(ns) & set(loose)
    tot = C.constant(0)
    for ns, D in by.items(): tot += functools.reduce(lambda x, n: x * P[n], ns, C.from_dict(D))
    co = list(tot.coeffs())
    if any(v > 0 for v in co): raise Bad(f'{name}: a positive coefficient')
    if not strict and not co: raise Bad(f'{name}: no contradiction')
    return name, use, len(T), len(co)


def equal(name, x, y):
    if not x == y: raise Bad(f'identity {name}')


def triangle(a, b, d): return {'d<a+b': a + b - d, 'd>a-b': d - a + b, 'd>b-a': d + a - b}


# ------------------------------------------------------------------------------------------------ 98346

def state_98346():
    P = Case(98346); out = []
    a, b, A, B, g, h, k, v = variables('a b A B g h k v'); c = 1 - v; sub = dict(a=a, b=b, c=c, A=A, B=B, g=g, h=h, k=k); P.known = [(2 - v).n]; P.signs_ok(sub)             # v = 1 - c, 0 < v < 2
    j = b * b; u, q, be, x = a * a / j, a * A / j, B / b, c * a / b; ga, et, ka = g / j, h / j, k / j
    P.row('q>u', ('side', (0, 1, 2), 5), q - u, sub); P.row('B>1', ('side', (0, 2, 3), 5), be - 1, sub); P.row('k>q', ('minor', 0, 1, 2, 4), ka - q, sub); P.row('k<B2', ('second', 3, 4, 5), be * be - ka, sub)
    P.row('g>1', ('second', 0, 3, 2), ga - 1, sub); P.row('g<u', ('second', 0, 1, 2), u - ga, sub); P.row('h<u', ('second', 1, 2, 0), u - et, sub)
    L1 = a*a*b*A - a*b*b*B - b*A*h + a*B*h + 2*a*b*A*B*c - 2*a*a*A*B; L2 = a*a*b*A - a*b*b*B - b*A*h + a*B*h + 2*b*b*A*B - 2*a*b*A*B*c
    P.row('L1', ('causal', (0, 2, 5), (1, 2, 5)), L1, sub); P.row('L2', ('causal', (0, 2, 5), (2, 3, 5)), L2, sub)
    z = lambda u, q, B: B * (q - u) - u * q * (B - 1)
    equal('r6', (L1 + L2) * a / b ** 5, 2 * (z(u, q, be) - et * (q - u * be)))
    def X24(u, q, B, h, k): s1, s2, r1, r2 = u + h, 1 + h, q + k*u/q, B + k/B; return 2*h*r1*r2 - (h + k)*(r1*s2 + r2*s1) + 2*k*s1*s2
    def C24(u, q, B, h, k): s1, s2, r1, r2 = u + h, 1 + h, q + k*u/q, B + k/B; return -4*(h - k)**2*u - 4*h*(r1**2 + u*r2**2) + 4*(h + k)*(r1*s1 + u*r2*s2) - 4*k*(s1**2 + u*s2**2) + (r1*s2 - r2*s1)**2
    def Z05(u, q, B, g): return q*q + u*B*B - (q - u)*(q - g) - u*(B - 1)*(B - g)
    def W05(u, q, B, g): return u*(q - u)*(q - g)*(B - 1)*(B - g)
    P.row('p24', ('pair', 2, 4), -(4*(ka - et)**2*x*x + 4*X24(u, q, be, et, ka)*x + C24(u, q, be, et, ka)), sub)
    P.row('p05', ('pair', 0, 5), (2*q*be*x - Z05(u, q, be, ga))**2 - 4*W05(u, q, be, ga), sub)
    # the inequalities in u, q, B, h, k alone;  y = x
    u, q, B, h, k, y, g = variables('u q B h k y g'); K = k - h; X, C = X24(u, q, B, h, k), C24(u, q, B, h, k)
    R = (q - u)*(k - q)*(q - h)*(k*u - h*q)*(B - 1)*(k - B)*(B - h)*(k - h*B)
    equal('w', q*q*B*B*(X*X - K*K*C), 4*R)
    f = lambda g: (2*q*B*y - Z05(u, q, B, g))**2 - 4*W05(u, q, B, g)
    lead = (f(g + 1) + f(g - 1) - 2*f(g)) / 2; equal('convex in g', lead, (q - u - u*(B - 1))**2)
    d0 = B - u*B + u; equal('z1', z(u, q, B) - u*(q - u*B), -B*(q - u)*(u - 1)); equal('z2', z(u, q, B), q*d0 - u*B); V = B*B - B + 1; equal('V', B*B*d0 - u*B, B*(B*B - u*V))
    cnt = []
    for g0 in (u, u.to(1)):
        Z, W = Z05(u, q, B, g0), W05(u, q, B, g0); Y = -(q*B*X + Z*K*K); equal('Y', Y / (2*q*B*K*K), -X/(2*K*K) - Z/(2*q*B)); En = 4*W*K**4 - 4*R - Y*Y; F = En*En - 16*Y*Y*R
        for name, w in (('E', En), ('F', F)):
            if name == 'F': w = w / K ** 4                                                           # K = k - h > 0
            if w.d != 1: raise Bad('98346: denominator')
            cnt.append(region_98346(w.n))
    out.append(('positive coefficients', cnt)); return P, out


def region_98346(w):
    """the polynomial w(u, q, B, h, k) at   B = 1 + b,  u = (1 + t B^2 / V) / (1 + t),  k = (q0 + r B^2) / (1 + r),  q = (q0 + s k) / (1 + s),  h = e / (1 + e) z / (q - u B),  q0 = u B / d0:
    after multiplication with positive factors all coefficients have to be >= 0.   Step by step, from h to B, each time without the factors that are positive"""
    C = w.context(); names = C.names(); D = fmpz_mpoly_ctx.get(['u', 'q', 'B', 'h', 'k', 't', 's', 'b', 'e', 'r'], Ordering.degrevlex); u, q, B, h, k, t, s, b, e, r = D.gens()
    w = w.compose(u, q, B, h, k, D.constant(0), D.constant(0), ctx=D)
    if w == 0: raise Bad('98346: 0')
    z = B * (q - u) - u * q * (B - 1); V = B * B - B + 1; d0 = B - u * B + u
    def step(w, x, num, den, positive):
        i = ['u', 'q', 'B', 'h', 'k'].index(x); L = {}
        for m, c in w.to_dict().items(): m = list(map(int, m)); j = m[i]; m[i] = 0; L.setdefault(j, {})[tuple(m)] = c
        n = max(L); w = sum((D.from_dict(c) * num ** j * den ** (n - j) for j, c in L.items()), D.constant(0))
        for f in positive:
            while True:
                a, rr = divmod(w, f)
                if rr != 0: break
                w = a
        return w
    w = step(w, 'h', e * z, (1 + e) * (q - u * B), [q - u * B, q - u, k - q, u, q, B, B - 1, 1 + e])
    w = step(w, 'q', u * B + s * k * d0, d0 * (1 + s), [1 + s, s, d0, u, B, B - 1, u - 1, k * d0 - u * B])
    w = step(w, 'k', u * B + r * B * B * d0, d0 * (1 + r), [1 + r, r, d0, u, B, B - 1, u - 1, B * B - u * V])
    w = step(w, 'u', V + t * B * B, V * (1 + t), [1 + t, t, V, B, B - 1, V + t * B * B])
    w = step(w, 'B', 1 + b, D.constant(1), [b, 1 + b])
    co = list(w.coeffs())
    if not co or any(c < 0 for c in co): raise Bad('98346: a negative coefficient')
    if any(any(int(e_) for e_ in m[:5]) for m in w.monoms()): raise Bad('98346: variables')
    return len(co)


# ------------------------------------------------------------------------------------------------ 279344

def state_279344():
    P = Case(279344); out = []
    a, b, w, A, B, g, h, k, v = variables('a b w A B g h k v'); c = 1 - w; sub = dict(a=a, b=b, c=c, A=A, B=B, g=-g, h=-h, k=k); P.known = [(2 - w).n]; P.signs_ok(sub)
    P.row('1', ('side', (1, 3, 5), 2), B - b, sub); P.row('2', ('minor', 0, 1, 4, 5), k - a*A, sub); P.row('3', ('causal', (1, 2, 4), (1, 3, 4)), h - 2*B, sub); P.row('4', ('side', (1, 3, 5), 4), a*A + B*B - B*h, sub)
    P.row('5', ('causal', (0, 3, 4), (0, 3, 5)), g*(a*A + k) - 2*b*A*B - 2*a*k, sub); P.row('6', ('causal', (0, 1, 3), (0, 2, 3)), 2*b*B - a*g, sub); P.row('7', ('pair', 0, 3), g*g - 4*b*B, sub)
    P.row('8', ('second', 2, 4, 0), a*a - a*A + b*h - 2*a*b*c, sub); u = lambda g: 2*A*B*(k - b*B)*c - (B - b)*B*(A*A + k) + g*A*(k - B*B); P.row('9', ('second', 3, 5, 1), u(-g), sub)
    U1 = (a - A)*(a - k/A); U2 = (b - B)*(b - k/B); m = (a*a + b*b - U1 - U2)/(2*a*b); W2 = U1*U2/(a*a*b*b); P.row('10', ('pair', 2, 5), W2 - (c - m)**2, sub)
    M_ = lambda a, b, A, B, k: ((a*a + b*b - (a - A)*(a - k/A) - (b - B)*(b - k/B))/(2*a*b), (a - A)*(a - k/A)*(b - B)*(b - k/B)/(a*a*b*b))
    c1 = lambda a, b, A, B: (a*a - a*A + b*(a*A + B*B)/B)/(2*a*b); c2 = lambda a, b, A, B, k, v: ((B - b)*B*(A*A + k) + 2*A*v*(k - B*B))/(2*A*B*(k - b*B))
    equal('aA>B2', (a*A + B*B - B*h) + B*(h - 2*B), a*A - B*B); equal('c1', a*a - a*A + b*h - 2*a*b*c, 2*a*b*(c1(a, b, A, B) - c) - b/B*(a*A + B*B - B*h)); equal('c2', u(-2*v), 2*A*B*(k - b*B)*(c - c2(a, b, A, B, k, v)))
    v, r, e, p, q = variables('v r e p q'); B = v + r; a = v*v/(v + e); b = v*v/B; A = (B*B + p)/a; k = B*B + p + q; m, W2 = M_(a, b, A, B, k); x = c2(a, b, A, B, k, v)
    out.append(certificate('279344_a', {'1-c2': 1 - x, 'M-c2': m - x})); out.append(certificate('279344_b', {'c1-c2': c1(a, b, A, B) - x, '1-c2': 1 - x, '-D': W2 - (x - m)**2})); return P, out


# ------------------------------------------------------------------------------------------------ 233621

def r60_233621(a, b, d, G, A, B, k):
    g = G + 1; C = a*a + b*b - d*d; M = b*b*(G + 1) - a*a + d*d + d*d/G
    return 2*A*A*B*B*a*b - A*A*B*a*k + 2*A*B**3*b*b*g - A*B*B*b*k*(2*G + 1) - A*b*k*k + 2*B*B*a*b*k - B*a*k*k + A*B*k*C - 2*A*B*(B*b - k)*M
def r62_233621(a, b, d, G, A, B, k, h):
    g = G + 1; C = a*a + b*b - d*d; M = b*b*(G + 1) - a*a + d*d + d*d/G
    return A*B*(A*A - k)*M - (A**4*B*a + A**3*B*B*b*g + A**3*b*k*g - A*A*B*a*k + A*A*B*k*g*C/a) - h*(A**3*B*G - A*A*B*a + A*A*B*g*C/a + A*B*B*b*g - A*B*k*G + A*b*k*g + B*a*k)


def state_233621():
    P = Case(233621); out = []; r60, r62 = r60_233621, r62_233621
    a, b, d, G, A, B, k, h = variables('a b d G A B k h'); c = (a*a + b*b - d*d)/(2*a*b); sub = dict(a=a, b=b, c=c, A=-A, B=B, g=-1 - G, h=-h, k=k); T = triangle(a, b, d)
    P.signs_ok(sub); equal('angle', (1 - c*c) * 4*a*a*b*b, (a + b - d)*(d - a + b)*(d + a - b)*(a + b + d)); P.known = [x.n for x in T.values()]                    # 1 - c^2 > 0:  a, b, d are the sides of a triangle
    P.given('g + 1', -1)                                                     # so g = -1 - G, G > 0
    P.row('1', ('side', (0, 3, 4), 5), b - B, sub); P.row('2', ('second', 0, 4, 3), B*B - k, sub); P.row('3', ('second', 0, 2, 1), A*A - k, sub); P.row('4', ('second', 1, 2, 5), a*A - h, sub); e = d/G
    P.row('5', ('second', 3, 5, 1), b*(b - B) - e*e, sub); P.row('6', ('causal', (0, 3, 5), (0, 4, 5)), r60(a, b, d, G, A, B, k), sub); P.row('7', ('second', 0, 1, 2), r62(a, b, d, G, A, B, k, h), sub)
    p = (a + A)*(a + k/A); q = (b - B)*(b - k/B); P.row('8', ('pair', 0, 5), (d*d - p - q)**2 - 4*p*q, sub)
    # dependence on G and h
    S = variables('a b d G A B k h P s'); a, b, d, G, A, B, k, h, p_, s = S
    equal('8 as a product', (d*d - p_*p_ - s*s)**2 - 4*p_*p_*s*s, (d + s + p_)*(d - s - p_)*(d + s - p_)*(d - s + p_))
    equal('7 is linear in h', r62(a, b, d, G, A, B, k, h + 1) - 2*r62(a, b, d, G, A, B, k, h) + r62(a, b, d, G, A, B, k, h - 1), h*0)
    M = b*b*(G + 1) - a*a + d*d + d*d/G; lin6 = r60(a, b, d, G, A, B, k) + 2*A*B*(B*b - k)*M; lin7 = r62(a, b, d, G, A, B, k, 0) - A*B*(A*A - k)*M
    for n, l in (('6', lin6), ('7', lin7)):                                                          # polynomials of degree <= 1 in G
        i = l.n.context().names().index('G')
        if int(l.d.degrees()[i]) or int(l.n.degrees()[i]) > 1: raise Bad('not linear in G')
    co = lambda f: f(2) - f(1); G1 = lambda f, x: f(a, b, d, d.to(x), A, B, k)
    # coefficient of G in 6: M contributes b^2, and d^2 / G -> 0
    c6 = (r60(a, b, d, d.to(2), A, B, k) + 2*A*B*(B*b - k)*(b*b*3 - a*a + d*d + d*d/2)) - (r60(a, b, d, d.to(1), A, B, k) + 2*A*B*(B*b - k)*(b*b*2 - a*a + d*d + d*d)) - 2*A*B*(B*b - k)*b*b
    equal('coefficient of G in 6', c6, -2*A*B*b*(b - B)*(B*b - k))
    R1 = lambda G: 2*(B*b - k)*r62(a, b, d, G, A, B, k, 0) + (A*A - k)*r60(a, b, d, G, A, B, k); r1 = R1(G); i = r1.n.context().names().index('G')
    if int(r1.d.degrees()[i]) or int(r1.n.degrees()[i]) != 1: raise Bad('R1 is not linear in G')
    slope = R1(d.to(2)) - R1(d.to(1)); equal('slope', slope, -2*A*b*k*(B*b - k)*(A*A + B*B + A*B*(a*a + b*b - d*d)/(a*b)))
    # I
    x, y, z, e, A, f, w = variables('x y z e A f w'); a, b, d, s = x + y, x + z, y + z, f + w; B = b - f; k = B*(b - s*s/f); equal('q', (b - B)*(b - k/B), s*s)
    out.append(certificate('233621_I', {'60': r60(a, b, d, d/e, A, B, k), 'cr': (d - s)**2 - (a + A)*(a + k/A), 'd>s': d - s}))
    # II, h = a A
    x, y, z, e, A, B, k = variables('x y z e A B k'); a, b, d = x + y, x + z, y + z; f = b - B
    out.append(certificate('233621_II_h', {'b>B': f, 'k<B2': B*B - k, 'A2>k': A*A - k, '21': b*f - e*e, '60': r60(a, b, d, d/e, A, B, k), '62': r62(a, b, d, d/e, A, B, k, a*A), 'cr1': (a + A)*(a + k/A) - d*d - f*(b - k/B) - 2*d*f}))
    # II, h = 0, r21 = 0
    v, q, n, a, A, d = variables('v q n a A d'); t = v + q; u = t + n; b = u*u; e = u*v; B = b - v*v; k = B*(b - t*t); equal('21', b*(b - B), e*e); equal('q', (b - B)*(b - k/B), (v*t)**2)
    out.append(certificate('233621_II_i', {'62': r62(a, b, d, d/e, A, B, k, 0), 'A2>k': A*A - k, 'cr': (a + A)*(a + k/A) - (d + v*t)**2, **triangle(a, b, d)}))
    # II, h = 0, r60 = 0
    v, q, j, a, A, d, e = variables('v q j a A d e'); t = v + q; b = t*t + j; B = b - v*v; k = B*j; equal('q', (b - B)*(b - k/B), (v*t)**2); r = r60(a, b, d, d/e, A, B, k); r2 = r62(a, b, d, d/e, A, B, k, 0)
    sl = -2*A*b*k*(B*b - k)*(A*A + B*B + A*B*(a*a + b*b - d*d)/(a*b))
    out.append(certificate('233621_II_ii', {'21': b*v*v - e*e, '60': r, '-60': -r, '62': r2, 'A2>k': A*A - k, 'R1': 2*(B*b - k)*r2 + (A*A - k)*r, '-c1': -sl, 'cr': (a + A)*(a + k/A) - (d + v*t)**2, **triangle(a, b, d)}, ('21', '60', '-60')))
    return P, out


# ------------------------------------------------------------------------------------------------ 107525

def state_107525():
    P = Case(107525); out = []
    a, b, d, G, A, B, k, h = variables('a b d G A B k h'); c = (a*a + b*b - d*d)/(2*a*b); sub = dict(a=a, b=b, c=c, A=-A, B=-B, g=-1 - G, h=-h, k=k); T = triangle(a, b, d)
    P.signs_ok(sub); equal('angle', (1 - c*c) * 4*a*a*b*b, (a + b - d)*(d - a + b)*(d + a - b)*(a + b + d)); P.known = [x.n for x in T.values()]
    P.given('g + 1', -1)                                                     # so g = -1 - G, G > 0
    K = k/A; L = k/B; X = a/G; Y = b*(G + 1)/G; e = d/G; f = b*(b + B)
    nn = lambda x, y: x*x + y*y + 2*c*x*y; N2 = nn(-X, Y); qN = N2 - (A + K)*X + (B + L)*Y + k; NP = nn(A - X, Y); p1 = (a + A)*(a + K); p2 = (b + B)*(b + L)
    P.row('1', ('second', 0, 4, 3), A - K, sub); P.row('2', ('second', 0, 1, 2), B - L, sub); P.row('3', ('second', 0, 4, 2), K*X - N2 - B*Y, sub); P.row('4', ('second', 2, 5, 3), e*e - f, sub)
    P.row('5', ('second', 0, 3, 4), A*(A*qN - K*NP) + h*(qN - NP), sub); P.row('6', ('pair', 0, 5), (d*d - p1 - p2)**2 - 4*p1*p2, sub)
    equal('|N-V|', nn(-X, Y - b), e*e); equal('|U-V|', nn(a, -b), d*d); equal('3 in G', G*(K*X - N2 - B*Y), a*(a + K) - (1 + G)*(f + d*d/G)); equal('power U', a*a + (A + K)*a + k, p1); equal('power V', b*b + (B + L)*b + k, p2)
    A, K, B, c, x, y, X, Y, b, bb = variables('A K B c x y X Y b bb'); k = A*K; L = k/B; t = K - x; n = lambda x, y: x*x + y*y + 2*c*x*y; q = lambda x, y: n(x, y) + (A + K)*x + (B + L)*y + k; m = lambda x, y: n(x, y) + K*x + B*y
    j = B - 2*K*c + K*K/B; qN = q(-X, Y); E = A*qN - K*n(A - X, Y); o = x*0
    equal('q - m', q(-x, y) - m(-x, y), A*t + L*y); equal('m', m(-x, y), n(t, y) + j*y - (A*t + L*y)*K/A); equal('q', q(-x, y), n(t, y) + j*y + (A*t + L*y)*(A - K)/A)
    equal('j', j*B, (B - K)**2 + 2*K*B*(1 - c)); equal('T(U)', q(x, o) - n(x + A, o), (x + A)*(K - A)); equal('l(P)', k*n(A - X, Y) - qN*A*A, -A*E)
    # l(x) = k |Nx|^2 - q(N) |x|^2 minus (k - q(N)) q(x) is affine;  its value at the origin
    aff = lambda x, y: k*n(x + X, y - Y) - qN*n(x, y) - (k - qN)*q(x, y)
    for (x1, y1, x2, y2) in ((x, y, X, Y),): equal('affine', aff(x1, y1) + aff(x2, y2), aff(x1 + x2, y1 + y2) + aff(o, o))
    equal('l(O)', aff(o, o), k*(2*n(-X, Y) - (A + K)*X + (B + L)*Y)); equal("V'", n(-X, Y - b) - b*(b + B), n(-X, Y) - b*(2*Y - 2*c*X + B))
    den = b*X + K*(Y - b); al = (bb*X + K*(Y - bb))/den; be = (bb - b)*X/den                          # N - V' = al (N - V) + be (P' - N), V' = (0, bb), P' = (-K, 0)
    equal('D1', al*(-X) + be*(X - K), -X); equal('D2', al*(Y - b) + be*(-Y), Y - bb)
    equal('F', B*q(o, y) - L*n(o, y + B), (B - L)*y*(y + B)); equal('l(R)', k*n(X, -B - Y) - qN*B*B, -B*(B*qN - L*n(X, -B - Y))); equal('q on a horizontal line', q(-x, Y), x*x - (A + K + 2*c*Y)*x + (Y + B)*(Y + L))
    equal('E', E, (A - K)*(n(-X, Y) - A*X) + A*(B + L - 2*c*K)*Y); equal('m(N)', m(-X, Y), X*X - (K + 2*c*Y)*X + Y*(Y + B))
    def rows(Y, p, q, K, w, X): n = Y + p; M = n + q; B = (M*M - Y*Y)/Y; L = (n*n - Y*Y)/Y; A = B*L/K; return {'A>K': A - K, 'e': (A - K)*(X*X + Y*Y - w*X*Y - A*X) + A*(B + L - w*K)*Y, 'cr': A + K + w*Y - 2*M*n/Y, 'w<2': 2 - w, 'w>-2': 2 + w}
    Y, p, q, r, K = variables('b p q r K'); M = Y + p + q; X = M + r; w = (X*X + M*M - K*X)/(Y*X); equal('m = 0', X*X - (K + w*Y)*X + M*M, K*0); out.append(certificate('107525_a', rows(Y, p, q, K, w, X), ('cr',)))
    Y, p, q, K, w = variables('b p q K w'); out.append(certificate('107525_b', rows(Y, p, q, K, 2 - w, Y + p + q), ('A>K', 'cr'))); return P, out


# ------------------------------------------------------------------------------------------------ 305384

def state_305384():
    P = Case(305384); out = []; i = five.NAMES.index
    a, b, w, A, B, g, h, k = variables('a b w A B g h k'); c = w - 1; P.known = [(2 - w).n]                # w = 1 + c, 0 < w < 2
    N_S, N_L, N_Z, N_r = ('second', 1, 3, 5), ('causal', (0, 1, 5), (1, 3, 5)), ('causal', (0, 4, 5), (1, 3, 5)), ('causal', (0, 2, 4), (1, 2, 5))
    def poly(n):
        """the irreducible factor of the fact n that contains k (there is one), with the sign that makes it > 0"""
        K = P.fact(*n); j, = [j for j in K if int(P.polys[j].degrees()[i('k')])]; return P.polys[j] * K[j]
    S, L, Z, r = map(poly, (N_S, N_L, N_Z, N_r)); a_, b_, c_, A_, B_, g_, h_, k_ = five.CTX.gens()
    for sgn, nm in ((1, 'k > 0'), (-1, 'k < 0')):
        sub = dict(a=a, b=b, c=c, A=-A, B=B, g=g, h=h, k=k*sgn); P.signs_ok(sub); kk = k*sgn; X = b*B
        P.row('1', ('minor', 0, 1, 3, 4), X - g, sub); P.row('2', ('minor', 0, 1, 4, 5), g - h, sub); P.row('3', ('second', 0, 1, 2), g - a*a, sub); P.row('4', ('side', (1, 3, 4), 2), b - B, sub); P.row('5', ('second', 0, 3, 5), A*A - X, sub)
        P.row('6', ('pair', 4, 5), k*k - 4*h, sub); P.row('7', ('causal', (0, 4, 5), (2, 4, 5)), B*kk + 2*h, sub); P.row('8', ('minor', 2, 3, 4, 5), B*B + B*kk + h, sub)
        for n, x in ((N_S, S), (N_L, L), (N_Z, Z), (N_r, r)): P.row(str(n), n, put(x, sub), sub)
    part = lambda p, v, e: five.CTX.from_dict({tuple(0 if j == i(v) else int(x) for j, x in enumerate(m)): co for m, co in p.to_dict().items() if int(m[i(v)]) == e})
    deg = lambda p, v: max(int(m[i(v)]) for m in p.monoms())
    if deg(S, 'g') != 1 or deg(L, 'g') != 1 or deg(Z, 'c') != 0 or deg(S, 'c') != 1: raise Bad('degrees')
    s1, s0, l1, l0 = part(S, 'g', 1), part(S, 'g', 0), part(L, 'g', 1), part(L, 'g', 0); E, rest = divmod(s1*l0 - l1*s0, a_*b_*(b_*B_ - h_)); F = a_*a_*l1 + l0; E1 = E.derivative(i('c'))
    if rest != 0 or deg(E, 'g') or deg(F, 'g') or deg(E, 'c') != 2 or deg(F, 'c') != 1: raise Bad('E, F')
    if part(S, 'c', 1) != 2*a_*A_*(b_*B_ - g_)*(b_*B_ - h_) or part(E, 'c', 2) != -4*a_*A_*A_*(b_*B_ - h_)**2 or part(F, 'c', 1) != -2*a_*b_*A_*(b_*B_ - h_)*(h_ - a_*a_): raise Bad('coefficients of c')
    # 1. k < 0
    s = a + g/a
    def parts(b, B, g, h, k, A):
        t1 = b*(B*B - B*k + h); z1 = B*b*b*k - 2*B*b*h - 2*b*b*h + b*h*k; S0 = A*A*(b*h - g*k + (B + b)*g - B*b*b) + 2*A*(b*B - g)*(b*B - h) + b*B*(B*g + B*h + b*h - b*B*k) - B*g*h
        return t1, z1, S0, A*A*(B*b**3 - B*b*h - b*b*g - 2*b*b*h + b*g*k + b*h*k - g*h) - B*b**3*h + B*b*b*g*k + B*b*b*h*k - 2*B*b*g*h - B*b*h*h - b*b*g*h + g*h*h
    t1, z1, S0, Z0 = parts(b, B, g, h, k, A); V = dict(a=a, b=b, c=a*0 - 1, A=-A, B=B, g=g, h=h, k=-k); equal('S at c = -1', put(S, V), a*(S0 + s*A*t1)); equal('Z', put(Z, V), a*(Z0 + s*A*z1))
    H, e, r_, p, q, A = variables('H e r p q x'); h = H*H; y2 = H + e; y1 = h/y2; k = y1 + y2; B = y1*H/(H + r_); g = h + p; b = (g + q)/B; t1, z1, S0, Z0 = parts(b, B, g, h, k, A); equal('t1', t1, b*(B - y1)*(B - y2))
    f1 = B*h - B*H*b + B*H*A - B*b*k + B*b*A + H**3 + h*b - h*A + H*b*A - H*k*A; f2 = B*h + B*H*b - B*H*A - B*b*k + B*b*A - H**3 + h*b - h*A - H*b*A + H*k*A
    if core_square_ok(t1) != 1 or core_square_ok(-z1) != 1 or core_square_ok(b - y2) != 1: raise Bad('signs')
    if core_square_ok((t1*Z0 - z1*S0)*f1*f2) != 1: raise Bad('f1 f2')
    out.append(certificate('305384_1a', {'L0': Z0, '-f1': -f1})); out.append(certificate('305384_1b', {'L0': Z0, 'f2': f2}))
    # 2. k > 0
    a, b, w, A, B, g, h, k = variables('a b w A B g h k'); c = w - 1; sub = dict(a=a, b=b, c=c, A=-A, B=B, g=g, h=h, k=k); X = b*B; U1 = (a + A)*(a + h/A); U2 = B*B + k*B + h
    P.row('9', ('pair', 2, 5), (c - (a*a + B*B - U1 - U2)/(2*a*B))**2 - U1*U2/(a*B)**2, sub); equal('r', put(r, sub), A*b*(U1 - U2) - A*(b - B)*(X - g))
    equal('s1', put(s1, sub), a*b*(A - B)**2 + a*B*(A*A - h) + 2*a*A*(X - h)*(1 + c) + 2*a*A*h + A*(b*B*B + a*A*k + b*B*k + b*h))
    equal('l1', -put(l1, sub), 2*a*b*b*A*(A - B) + a*h*(A*A - h) + 2*a*b*A*(X - h)*(1 + c) + 2*a*b*A*h + a*b*B*A*A + 2*a*b*A*A*k + b*b*A*B*k + 2*b*b*A*h + a*b*B*h + 2*b*A*B*h + b*A*h*k)
    if core_square_ok(U1 - a*a) != 1 or core_square_ok(U2 - B*B) != 1: raise Bad('U1, U2')
    def rows(a, B, d, w, m, X, c):
        q = a + w; l = 1 + m; A = l*l*q - a; h = A*w; v = l*q - d; k = (v*v - B*B - h)/B; V = dict(a=a, b=X/B, c=c, A=-A, B=B, g=a*0, h=h, k=k)
        equal('U1', (a + A)*(a + h/A), (l*q)**2); equal('U2', B*B + k*B + h, v*v); equal('A2 - h', A*A - h, A*(A - w))
        return {'k>0': k, 'X>h': X - h, 'X>a2': X - a*a, 'X>B2': X - B*B, 'u>0': v, 'h>a2': h - a*a, 'a2>h': a*a - h, 'E': put(E, V), 'dE': put(E1, V), 'E2': put(F, V)}
    def three(name, R):
        for n, own in ('d', ['dE']), ('h', ['h>a2', 'E']), ('a', ['a2>h', 'E', 'E2']): out.append(certificate(name + n, {x: R[x] for x in ['k>0', 'X>h', 'X>a2', 'X>B2', 'u>0'] + own}))
    x, y, z, w, m, X = variables('x y z w m X'); a, B, d = x + y, x + z, y + z; three('305384_2', rows(a, B, d, w, m, X, (a*a + B*B - d*d)/(2*a*B)))
    a, B, w, m, e, X = variables('a B w m e X'); three('305384_3', rows(a, B, a + B + e, w, m, X, a*0 - 1)); return P, out


if __name__ == '__main__':
    for i in map(int, sys.argv[1:] or [98346, 279344, 233621, 107525, 305384]):
        t = time.time()
        try: P, out = globals()[f'state_{i}'](); print(i, 'CONFIRMED', 'facts', P.nfacts, 'used', len(P.used), f'{time.time() - t:.1f}s', flush=True); [print('    ', x, flush=True) for x in out]
        except Bad as e: print(i, 'NOT confirmed:', e, f'{time.time() - t:.1f}s', flush=True)
