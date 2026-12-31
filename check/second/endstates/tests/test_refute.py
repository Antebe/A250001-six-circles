"""test_refute.py -- are the rules of refute.py sound?   Take a point y of the open orthant with rational coordinates and polynomials;  the statements "f_k(y) > 0 / < 0" are true.  Then apply the
rules (elimination of a variable with all pairs of restrictions, "add" steps, settling with lemmas that are true at y) and test with exact arithmetic that every derived statement is true at y.
A true statement can never give a contradiction.   Two sources of polynomials: random sparse ones (all kinds of restrictions occur), and the lists of the certificates.
usage: test_refute.py SEED COUNT"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import sys, os, json, gzip, random, time, itertools
from fractions import Fraction as Fr
from collections import Counter
import refute
HERE = os.path.dirname(os.path.abspath(__file__)); CERT = SIX + '/proofs/keyflow/touchpt/'


def value(p, y):
    s = Fr(0)
    for m, c in p.to_dict().items():
        t = Fr(int(c))
        for i, e in enumerate(m):
            if e: t *= y[i] ** int(e)
        s += t
    return s


class Truth:
    def __init__(s, P, y): s.P, s.y, s.c = P, y, {}
    def sign(s, k):
        if k not in s.c: v = value(s.P.polys[k], s.y); s.c[k] = (v > 0) - (v < 0)
        return s.c[k]
    def lit(s, l):
        g, K = l
        for k in K: g *= s.sign(k)
        if g == 0: raise ZeroDivisionError
        return g > 0
    def clause(s, C): return any(all(s.lit(l) for l in a) for a in C)


def check(pt, T, before):
    """all statements of the point that are new;  the number of them, and the false ones"""
    n = 0; bad = []
    for k, g in pt.sign.items():
        if k in before[0]: continue
        n += 1
        if T.sign(k) != g: bad.append(('sign', k))
    for K, g in pt.prod.items():
        n += 1
        if not T.lit((g, K)): bad.append(('prod', K))
    for C in pt.clauses:
        n += 1
        if not T.clause(C): bad.append(('clause', C))
    return n, bad


def random_poly(P, rnd, deg):
    d = {}
    for _ in range(rnd.randint(2, 6)):
        m = [rnd.choice((0, 0, 1, 2)) for _ in range(P.n)]; m[0] = rnd.choice([0] + deg); d[tuple(m)] = rnd.choice((-1, 1)) * rnd.randint(1, 9)
    d.setdefault(tuple([max(deg)] + [rnd.choice((0, 1)) for _ in range(P.n - 1)]), rnd.choice((-3, 2))); return P.ctx.from_dict(d)


def one(rnd, stat):
    if rnd.random() < .7:                                                                            # random polynomials in 4 variables, X = x^e
        P = refute.Pool('xabc'); e = rnd.choice((1, 1, 2)); deg = [e, 2 * e]
        for _ in range(rnd.randint(3, 6)): P.literal(random_poly(P, rnd, deg))
        if rnd.random() < .3 and e == 2: P.literal(P.ctx.from_dict({(1, 1, 0, 0): rnd.randint(1, 5), (0, 0, 1, 0): -rnd.randint(1, 5)}))
    else:
        f = rnd.choice([x for x in os.listdir(CERT) if x[0] != '8']); c = next(iter(json.load(gzip.open(CERT + f))['cases'].values())); P = refute.Pool(c['vars']); e = rnd.choice((1, 1, 2, 2))
        for T in rnd.sample(c['polys'], min(len(c['polys']), rnd.randint(5, 25))): P.literal(P.ctx.from_dict({tuple(t[1:]): t[0] for t in T}))
    y = [Fr(rnd.randint(1, 9973), rnd.randint(1, 9973)) for _ in range(P.n)]; T = Truth(P, y); n0 = len(P.polys)
    if n0 < 2 or any(T.sign(k) == 0 for k in range(n0)): return
    pt = refute.Point(P, []); x = 0 if P.n == 4 else rnd.choice([i for i in range(P.n) if any(P.exps(k, i)[0] for k in range(n0))])
    for k in range(n0): pt.sign[k] = T.sign(k)
    # the derivatives decide between the kinds 'hi' and 'lo': give their signs too
    for k in range(n0):
        d, g = P.exps(k, x)
        if g % e == 0 and 0 < d == 2 * e:
            c = P.coeffs(P.polys[k], x, e); l = P.literal(c[1] + 2 * c[2] * P.gens[x] ** e); l2 = P.literal(c[2])
            for l in (l, l2):
                if l and l[1]:
                    for j in l[1]: pt.sign[j] = T.sign(j)
        elif g % e == 0 and d:
            for q in P.coeffs(P.polys[k], x, e):
                l = P.literal(q)
                if l and l[1]:
                    for j in l[1]: pt.sign[j] = T.sign(j)
        elif d == g and d:
            for q in P.coeffs(P.polys[k], x, g):
                l = P.literal(q)
                if l and l[1]:
                    for j in l[1]: pt.sign[j] = T.sign(j)
    if 0 in pt.sign.values(): return                                                                 # not a generic point
    before = (dict(pt.sign),)
    try:
        # add steps
        for _ in range(4):
            f, b = rnd.sample(range(n0), 2) if n0 > 1 else (0, 0)
            if P.exps(b, x)[0] == e and P.exps(f, x)[0] and all(P.exps(k, x)[1] % e == 0 for k in (f, b)):
                p = pt.combine(f, b, x, e, rnd.choice((0, 1)))
                if p is not None:
                    stat['add'] += 1
                    if p == 0 or value(p, y) <= 0: stat['FALSE add'] += 1; print('FALSE add', P.polys[f], P.polys[b], y, flush=True)
        R = [pt.restriction(k, x, e) for k in list(pt.sign) if P.exps(k, x)[0]]
        X = y[x] ** e
        for r in R:                                                                                 # the restriction itself is true
            if not r: continue
            stat[r[0]] += 1
            if r[0] in '<>': nn, d = value(r[1], y), value(r[2], y); ok = d > 0 and ((X > nn / d) if r[0] == '>' else (X < nn / d))
            else:
                c0, c1, c2 = (value(q, y) for q in r[1]); fx = c0 + c1 * X + c2 * X * X; dx = c1 + 2 * c2 * X; ok = fx > 0 and ((c2 < 0) if r[0] == 'in' else c2 > 0 and (dx > 0 if r[0] == 'hi' else dx < 0))
            if not ok: stat['FALSE restriction'] += 1; print('FALSE restriction', r, y, flush=True)
        for a, b in itertools.combinations([r for r in R if r], 2): stat['+'.join(sorted((a[0], b[0])))] += 1
        J = {k for k in pt.sign if P.exps(k, x)[0] and pt.restriction(k, x, e)}
        if len(J) > 7: J = set(rnd.sample(sorted(J), 7))
        pt.eliminate(x, e, J, small=10 ** 9); pt.settle()
    except refute.Contradiction: stat['FALSE contradiction'] += 1; print('FALSE contradiction', [str(p) for p in P.polys[:n0]], y, x, e, flush=True); return
    n, bad = check(pt, T, before); stat['derived'] += n; stat['points'] += 1
    if bad: stat['FALSE'] += len(bad); print('FALSE', bad[:3], y, flush=True)


if __name__ == '__main__':
    seed, count = int(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(seed); stat = Counter(); t = time.time()
    for i in range(count):
        try: one(rnd, stat)
        except ZeroDivisionError: stat['zero'] += 1
    print(f'{time.time() - t:.0f}s', dict(stat))
