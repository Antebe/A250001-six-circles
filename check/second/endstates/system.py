"""system.py -- the facts of a touchpt state as polynomials in the parameters of its chart, and the cases of signs.  My own code.

polynomials(ch):  [(name, polynomials, names of unknown signs, sign)]:  sign(product of the polynomials) * prod(unknown signs) = sign  at the parameters of every realization (after a small change if ch.perturb).
The unknown signs are o0..o5, o, o' (facts.py) and the signs of the parameters x_i (as names of the variables).
If the chart has an equation E = 0, E = (monomials that are not 0) * f, f = A + B t irreducible, then t = -A / B is put in (`Solved`)."""
import itertools, functools
import facts
from arr import C6, Bad
from chart import CTX, NAMES, GEN, ONE, ZERO, E, X, Q, QS, dot, lin, primitive, exact, DET, QIJ, q


def vectors(ch):
    """named points: {name: (vector, polynomials whose product has the sign that makes it a future vector)}, the X_z, T_w and the second crossings of pairs in exactly one z"""
    S = ch.S; b0 = ch.base[0]; out = {}
    for p, v in ch.P.items(): out[p] = v, ([] if p in ch.base else [-Q(v, ch.P[b0])])            # two different future vectors of the sphere have Q < 0
    for z in S.z:
        for x, y in itertools.combinations(z, 2):
            if sum({x, y} <= set(t) for t in S.z) > 1: continue
            p = ('Z', z); V = ch.P[p]; res = {}
            for i in range(4):
                Y = X(ch.H[x], ch.H[y], E[i])
                if all(t == 0 for t in Y): continue
                w = lin((Q(Y, Y), V), (-2 * Q(V, Y), Y))
                if all(t == 0 for t in w): continue                                              # Y is a multiple of V
                res[i] = primitive(w)[0]
            # Y = the point of the line with v_i = 0:  Y is not 0 and not a multiple of X_z if the i-th coordinate of X_z is not 0
            good = [i for i in range(4) if p == ch.base[i] or ch.independent([p] + [b for j, b in enumerate(ch.base) if j != i])]
            if good: ch.why.append((f'second crossing of {x}, {y}: coordinate {good[0]} of {p}', 'basis vector' if p in ch.base else 'three on a circle')); res = [res[good[0]]]
            else:                                                                                    # one coordinate is not 0 at each position:  so it is enough that all i give the same vector
                if len(res) != sum(v != 0 for v in V): raise Bad('second crossing: a coordinate')
                res = list(res.values())
                if any(r != res[0] and r != [-t for t in res[0]] for r in res): raise Bad(f'second crossing of {x}, {y}')
                ch.why.append((f'second crossing of {x}, {y}', 'the same vector for all coordinate planes'))
            w = res[0]; out[S.second(x, y)] = w, [-Q(w, V)] + out[p][1]
            for t in (Q(w, w), dot(ch.H[x], w), dot(ch.H[y], w)):
                if t != 0: ch.open.append(t)
    return out


def polynomials(ch):
    S = ch.S; H = ch.H; V = vectors(ch); F = facts.facts(S, list(V), ch.base); out = [(('det',), [DET], (), -1)] + [(('q', i, j), [q(i, j)], (), 1) for i, j in QIJ]; Xt = {}
    def Xof(t):
        if t not in Xt: Xt[t] = X(*[H[c] for c in t])
        return Xt[t]
    for name, ex, circles, glob, sign in F:
        k = ex[0]
        if k == 'one': p = []
        elif k == 'det': p = [dot(H[ex[1]], X(*[H[c] for c in ex[2:]]))]
        elif k == 'at': v, n = V[ex[1]]; p = [dot(H[ex[2]], v)] + n
        elif k == 'QQ': p = [Q(Xof(ex[1]), Xof(ex[2]))]
        elif k == 'QF': v, n = V[ex[2]]; p = [Q(Xof(ex[1]), v)] + n
        elif k == 'disc': x, y = ex[1:]; p = [QS(H[x], H[x]) * QS(H[y], H[y]) - QS(H[x], H[y]) ** 2]
        elif k == 'dual': p = [QS(H[ex[1]], H[ex[2]])]
        elif k == 'ord':
            c = ex[1]; pts = [V[p] for p in ex[2:]]; N = X(*[v for v, _ in pts]); w = next(i for i in range(4) if not ch.on(ch.base[i], c))      # c(V_w) is not 0
            for i in range(4):
                t = N[w] * H[c][i] - N[i] * H[c][w]
                if t != 0: ch.open.append(t)
            p = [N[w], H[c][w]] + pts[0][1] + pts[1][1] + pts[2][1]
        else: raise Bad(k)
        if any(t == 0 for t in p): raise Bad(f'{name} is always 0')
        out.append((name, p, tuple(f'o{c}' for c in circles) + glob, sign))
    return out


class Solved:
    """the equation f = A + B t = 0 is used to remove t"""
    def __init__(s, ch, var, factor):
        s.t = var; i = NAMES.index(var); s.i = i; f = factor
        c, L = ch.E.factor(); match = [g for g, e in L if g == f or g == -f]
        if len(match) != 1: raise Bad('the factor does not divide the equation')
        s.rest = [(str(g), int(e)) for g, e in L if g != match[0]]
        for g, e in L:                                                                                # the other factors are not 0 at every realization
            if g == match[0]:
                if int(e) != 1: raise Bad('double factor')
                continue
            n = str(g)
            if n not in NAMES or (n in ch.par and ch.par[n][0] != 'value'): raise Bad(f'a factor of E that is not known to be different from 0: {n}')
        P = s.split(f)
        if len(P) != 2: raise Bad('the equation is not linear in the parameter')
        s.A, s.B = P; s.f = f
        if s.A == 0 or s.B == 0: raise Bad('equation')
        if len(s.A.gcd(s.B)) != 1 or any(map(int, s.A.gcd(s.B).degrees())): raise Bad('A and B have a common factor')
        for t in ch.open:                                                                             # every incidence holds where f = 0
            if divmod(t, f)[1] != 0: raise Bad('an incidence does not hold on f = 0')

    def split(s, g):
        """[g_0, g_1, ..] with g = sum g_i t^i"""
        D = {}
        for m, c in g.to_dict().items(): m = list(map(int, m)); k = m[s.i]; m[s.i] = 0; D.setdefault(k, {})[tuple(m)] = c
        return [CTX.from_dict(D.get(k, {})) for k in range(max(D, default=0) + 1)]

    def put(s, F):
        """the facts at t = -A / B:  B^n g(-A / B) for even n (n >= the degree of g in t)"""
        out = [(('solve',), [-s.A, s.B], (s.t,) if s.t[0] == 'x' else (), 1)]
        for name, G, un, sign in F:
            if name[0] == 'q' and str(G[0]) == s.t: continue
            R = []
            for g in G:
                L = s.split(g); n = len(L) - 1; r = ZERO
                for k, c in enumerate(L): r += c * (-s.A) ** k * s.B ** (n - k)                       # B^n g(-A / B)
                if r == 0: raise Bad(f'{name} is always 0 on the equation')
                R += [r] + [s.B] * (n % 2)
            out.append((name, R, un, sign))
        return out


def factored(F):
    """[(name, {factor number}, unknown signs, sign)], the list of irreducible polynomials with positive leading coefficient;  the products are tested"""
    no = {}; polys = []; out = []; cache = {}
    def split(g):
        c, L = g.factor(); t = CTX.constant(c); s = 1 if c > 0 else -1; K = set()
        for f, e in L: t *= f ** int(e)
        if t != g: raise Bad('factorization')
        for f, e in L:
            k = f if f.leading_coefficient() > 0 else -f
            if k != f and int(e) % 2: s = -s
            if int(e) % 2 == 0: continue
            n = no.get(str(k))
            if n is None: n = no[str(k)] = len(polys); polys.append(k)
            K ^= {n}
        return s, frozenset(K)
    for name, G, un, sign in F:
        s = sign; K = frozenset()
        for g in G:
            key = str(g)
            if key not in cache: cache[key] = split(g)
            s *= cache[key][0]; K ^= cache[key][1]
        out.append((name, K, un, s))
    return out, polys


def sign_cases(ch, FF, polys, solved=None):
    """all assignments of signs to the parameters for which the facts have a solution as equations of signs.
    yields (signs of the parameters, {polynomial number: its sign}, [(set of polynomial numbers, sign of the product)], known global signs)"""
    names = [n for n in NAMES if n[0] == 'x' and int(n[1:]) < ch.n]; glob = [f'o{c}' for c in C6] + ['o', "o'"]
    var = {k: str(p) for k, p in enumerate(polys) if str(p) in NAMES}
    free = [n for n in names if n not in ch.gauge]; terms = [[(tuple(i for i, e in enumerate(m) if e & 1), 1 if c > 0 else -1) for m, c in p.to_dict().items()] for p in polys]
    idx = {n: i for i, n in enumerate(glob)}
    for k in range(len(polys)): idx[k] = len(idx)
    for sv in itertools.product((1, -1), repeat=len(free)):
        sg = {n: 1 for n in NAMES}; sg.update(zip(free, sv)); val = [sg[n] for n in NAMES]; F = {}
        for k, T in enumerate(terms):
            S = {c * functools.reduce(lambda a, i: a * val[i], m, 1) for m, c in T}
            if len(S) == 1: F[k] = S.pop()
        rows = {}                                                                                    # linear equations over GF(2): pivot -> (mask, bit)
        def insert(mask, bit):
            for p, (m, b) in rows.items():
                if mask >> p & 1: mask ^= m; bit ^= b
            if not mask: return not bit
            p = (mask & -mask).bit_length() - 1                                                       # the lowest unknown (the global signs first)
            for r, (m, b) in rows.items():
                if m >> p & 1: rows[r] = m ^ mask, b ^ bit
            rows[p] = mask, bit; return True
        ok = True
        for name, K, un, s in FF:
            mask = 0; b = s < 0
            for k in K:
                if k in F: b ^= F[k] < 0
                else: mask ^= 1 << idx[k]
            for u in un:
                if u in idx: mask ^= 1 << idx[u]
                else: b ^= sg[u] < 0
            if not insert(mask, b): ok = False; break
        if not ok: continue
        G = {}; rel = []
        for p, (m, b) in rows.items():
            K = [k for k in range(len(polys)) if m >> idx[k] & 1]
            if p < len(glob):
                if m == 1 << p: G[glob[p]] = -1 if b else 1
                continue                                                                              # an equation that only defines a global sign
            if len(K) == 1: F[K[0]] = -1 if b else 1
            else: rel.append((frozenset(K), -1 if b else 1))
        yield {n: sg[n] for n in names}, F, rel, G


def build(S, cert):
    """(chart, facts with their factors, irreducible polynomials, solved)"""
    import chart
    ch = chart.Chart(S, cert); F = polynomials(ch); so = None
    if ch.E is not None:
        v = cert['solve']
        if v.get('dir') is not None: raise Bad('direction')
        f = CTX.from_dict({tuple(e[:len(NAMES)]): c for c, e in v['factor']})
        if any(any(e[len(NAMES):]) for _, e in v['factor']): raise Bad('factor')
        so = Solved(ch, NAMES[v['for']], f); F = so.put(F)
    elif ch.open: raise Bad('an incidence does not hold')
    FF, polys = factored(F); return ch, F, FF, polys, so
