"""tanchk: my own checker for the tangent-length certificates (proofs/tangent/<id>.json.gz), written for this review from paper
section 12 (Lemma 12.1) and the row names of the files.  It uses none of the first programs: the arrangement is read from data/arr_6.txt
(arr.py), the cases are enumerated by cases.py, every row is derived again here, the multipliers are found modulo primes and the
identities are verified exactly in integers (linalg.verify).

Accepted row kinds (the ones that occur in the 65 files; any other kind is refused):
  s X        w Q(X,X) > 0                      w = side of X (+1 outside, -1 inside)
  l X Y s    s Q(X,Y) > 0                      s known: a row of the case, or the sign on a crossing line (below)
  c X Y s    s Q(X,Y) - t_X t_Y > 0            X, Y on one side, on the line of a crossing pair, s known        (12.1 a)
  n X Y s    t_X t_Y + s Q(X,Y) > 0            X, Y on the line of a pair that does not cross                    (12.1 b)
  o X Y s    s Q(X,Y) - t_X t_Y > 0            X, Y outside and sX X > sY Y (or the converse), sX sY = s        (12.1 d, e)
  p f g      product of two of: t X (t_X > 0); d e X Y Z (|YZ| t_X + |XZ| t_Y - |XY| t_Z > 0 on a non-crossing line e);
             r e X Y Z (|XY| t_Z - |YZ| t_X - |XZ| t_Y > 0 on a crossing line e, Z = uX + vY, u v w s > 0, s the sign of Q(X,Y))
  P f g      product of two rows of the kinds s, l (l: also when the sign is known from the order)
  C X Y      Q(X,Y)^2 - T_X T_Y > 0            X or Y inside, or on a crossing line, or compared by the order    (12.1 a, c, d)
  F X U a V b   ab (Q(U,X) Q(X,V) - T_X Q(U,V)) > 0   X outside, a X_U and b X_V project into one nappe along X     (12.1 f)
  T2 [X..] [[k, m, c]..]   (sum_k p_k(h) t_{X_k})^2 >= 0, points on one side   (not strict)
Signs on a crossing line: the case puts the two vertices (the zeros of Q on the line) in given sectors of the 8 signed rays; two
signed rays in one quadrant of the null cross have Q(u, w) of the sign of the quadrant, in opposite quadrants the other sign."""
import sys, os, json, gzip, itertools, time
from fractions import Fraction
from math import gcd
TOOLS = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, TOOLS)
import frame as FR, cases as CS, arr, linalg

PAIRS = [(a, b) for a in range(4) for b in range(a, 4)]
SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; DATA = SIX + '/check/work/data/arr_6.txt'
CERTDIR = os.environ.get('CERTDIR', SIX + '/proofs/tangent')
P = FR.padd; M_ = FR.pmul; SC = FR.pscale
sgn = CS.sgn


class Bad(Exception): pass


def qform(X, Y, f=1):
    """f Q(X, Y) as {('q', n): poly}"""
    out = {}
    for n, (a, b) in enumerate(PAIRS):
        p = M_(X[a], Y[a]) if a == b else P(M_(X[a], Y[b]), M_(X[b], Y[a]))
        if p and f: out[('q', n)] = SC(p, f)
    return out


def qq(F, G, f=1):
    """f F G for two q-linear forms: {('qq', m, n): poly}"""
    out = {}
    for (_, m), u in F.items():
        for (_, n), v in G.items():
            k = ('qq', min(m, n), max(m, n)); out[k] = P(out.get(k, {}), M_(u, v), f)
    return {k: v for k, v in out.items() if v}


def addrow(A, B, f=1):
    out = dict(A)
    for k, v in B.items():
        w = P(out.get(k, {}), v, f)
        if w: out[k] = w
        else: out.pop(k, None)
    return out


class Case:
    """the rows of one case of my enumeration, as polynomials in the gaps g"""
    def __init__(s, order, cs):
        s.order = tuple(order); s.cs = cs; s.geo = CS.geo(s.order); s.F = s.geo.F; s.X = s.F.X
        s.side = {t: w for t, w in cs['side'].items()}
        if cs['conflict']: raise Bad('a case with a point on both sides')
        s.cross = cs['cross']; s.non = cs['non']; s.lin = cs['lin']; s.cache = {}
        s._linesign(); s._order()

    # ---- signs of Q on the crossing lines
    def _linesign(s):
        s.lsign = {}
        for e in s.cross:
            oth, rays, sv, _ = s.geo.lines[e]; a0, a1 = s.cs['vsec'][e]
            null = {a0 % 8, a1 % 8, (a0 + 4) % 8, (a1 + 4) % 8}; groups = []; cur = []
            for d in range(1, 9):
                t = (a0 + d) % 8; cur.append(rays[t])
                if t in null: groups.append(cur); cur = []
            assert not cur and len(groups) == len(null)
            ng = len(groups); where = {lab: gi for gi, G in enumerate(groups) for lab in G}
            ins = s.cs['insarc'].get(e, [])
            if a0 == a1: timelike = [False] * ng
            else:
                gi = {where[lab] for lab in ins}; assert len(gi) == 1; g0 = gi.pop()
                timelike = [((gi_ - g0) % 2 == 0) for gi_ in range(ng)] if ng == 4 else [True, True]
            for k1, k2 in itertools.combinations_with_replacement(oth, 2):
                a, b = where[(k1, 1)], where[(k2, 1)]; t1, t2 = tuple(sorted(e + (k1,))), tuple(sorted(e + (k2,)))
                if a == b: v = -1 if timelike[a] else 1
                elif (b - a) % ng == ng // 2: v = 1 if timelike[a] else -1
                else: v = None
                if v is not None: s.lsign.setdefault((min(t1, t2), max(t1, t2)), {})[e] = v
                if t1 == t2: assert v == s.side[t1], ('line sign and side disagree', e, t1)
        for k, d in s.lsign.items(): assert len(set(d.values())) == 1, ('two lines give different signs', k)

    def linesign(s, a, b):
        d = s.lsign.get((min(a, b), max(a, b)))
        return next(iter(d.values())) if d else None

    # ---- the order "in front of" (12.1 d, e)
    def _order(s):
        H, Xn = s.geo.Hn, s.geo.Xn; R = set()
        for e in s.cross:
            r0, r1 = s.geo.lines[e][3]; w = lambda a, b: Xn[a][r0] * Xn[b][r1] - Xn[a][r1] * Xn[b][r0]
            on = [t for t in FR.TRI if set(e) <= set(t)]; out = [t for t in on if s.side[t] == 1]
            inner = [[(t, s.cs['fut'][t])] for t in on if s.side[t] == -1]
            if e in s.cs['sector']: Pt, cP, Rt, cR = s.cs['sector'][e]; inner.append([(Pt, cP), (Rt, cR)])
            for u in inner:
                for x, y in itertools.combinations(out, 2):
                    A = {sgn(c * w(z, y) * w(x, y)) for z, c in u} - {0}; B = {sgn(c * w(x, z) * w(x, y)) for z, c in u} - {0}
                    if len(A) == 1 and len(B) == 1:
                        a, b = A.pop(), B.pop(); R |= {(x, a, y, -b), (y, b, x, -a)}
        while True:
            N = {(x, a, z, c) for x, a, y, b in R for y2, b2, z, c in R if (y, b) == (y2, b2)} - R
            if not N: break
            R |= N
        s.rel = R

    def compared(s, a, b, sg=None):
        if s.side[a] != 1 or s.side[b] != 1: return False
        return any((a, x, b, x * z) in s.rel or (b, x, a, x * z) in s.rel for x in (1, -1) for z in ((sg,) if sg else (1, -1)))

    def known(s, a, b, sg, order=False):
        """is s Q(X_a, X_b) > 0 known (a row of the case, the sign on a crossing line, or from the order)"""
        if (sg, min(a, b), max(a, b)) in s.lin: return True
        if s.linesign(a, b) == sg: return True
        return order and a != b and s.compared(a, b, sg)

    def on_cross(s, a, b):
        e = tuple(sorted(set(a) & set(b))); return len(e) == 2 and e in s.cross

    def on_non(s, a, b):
        e = tuple(sorted(set(a) & set(b))); return len(e) == 2 and e in s.non

    # ---- polynomials
    def Q(s, a, b, f=1): return qform(s.X[a], s.X[b], f)

    def y(s, a, b):
        if s.side[a] != s.side[b]: raise Bad('points on different sides')
        return s.Q(a, a, s.side[a]) if a == b else {('y', min(a, b), max(a, b)): FR.ONE}

    def absminor(s, a, b):
        S = tuple(sorted(set(a) | set(b)))
        if len(S) != 4: raise Bad('no minor')
        return SC(s.F.minor[S], s.F.msign[S])

    def linear(s, f):
        """a linear inequality in the t: ({point: poly}, side)"""
        if f[0] == 't':
            return {f[1]: FR.ONE}, s.side[f[1]]
        k, e, a, b, c = f
        if k not in ('d', 'r') or len(e) != 2 or e[0] >= e[1] or len({a, b, c}) != 3 or not all(set(e) <= set(t) for t in (a, b, c)): raise Bad('bad triangle row')
        ab, bc, ac = s.absminor(a, b), s.absminor(b, c), s.absminor(a, c)
        # |ab| X_c = u0 |bc| X_a + u1 |ac| X_b  as polynomials
        H, Xn = s.geo.Hn, s.geo.Xn; g = CS.SAMPLE
        vab, vbc, vac = FR.peval(ab, g), FR.peval(bc, g), FR.peval(ac, g)
        u = None
        for u0, u1 in itertools.product((1, -1), repeat=2):
            if all(vab * zc == u0 * vbc * za + u1 * vac * zb for za, zb, zc in zip(Xn[a], Xn[b], Xn[c])): u = (u0, u1); break
        if u is None: raise Bad('relation of three points')
        for xa, xb, xc in zip(s.X[a], s.X[b], s.X[c]):
            if P(P(M_(ab, xc), M_(bc, xa), -u[0]), M_(ac, xb), -u[1]): raise Bad('relation of three points (polynomials)')
        if k == 'd':
            if e not in s.non: raise Bad('d row on a crossing line')
            return {a: bc, b: ac, c: SC(ab, -1)}, 1
        if e not in s.cross: raise Bad('r row on a non-crossing line')
        w = s.side[a]
        if not (s.side[b] == w and s.side[c] == w): raise Bad('r row with points on different sides')
        sab = 1 if s.known(a, b, 1) else (-1 if s.known(a, b, -1) else None)
        if sab is None or u[0] * u[1] * sab * w != 1: raise Bad('reversed triangle inequality without its condition')
        return {c: ab, a: SC(bc, -1), b: SC(ac, -1)}, w

    def row(s, r):
        """(polynomial row in g, strict)"""
        if r in s.cache: return s.cache[r]
        k = r[0]
        if k == 's': out = s.y(r[1], r[1]); st = True
        elif k in ('l', 'c', 'n', 'o'):
            _, a, b, sg = r
            if sg not in (1, -1) or a not in s.X or b not in s.X: raise Bad('bad row')
            if k == 'l':
                if not s.known(a, b, sg): raise Bad('sign of Q(X,Y) not known')
                out = s.Q(a, b, sg)
            elif k == 'c':
                if a == b or not s.on_cross(a, b) or not s.known(a, b, sg): raise Bad('c row without its conditions')
                out = addrow(s.Q(a, b, sg), s.y(a, b), -1)
            elif k == 'n':
                if a == b or not s.on_non(a, b): raise Bad('n row without its conditions')
                out = addrow(s.Q(a, b, sg), s.y(a, b))
            else:
                if a == b or not s.compared(a, b, sg): raise Bad('o row: points not compared')
                out = addrow(s.Q(a, b, sg), s.y(a, b), -1)
            st = True
        elif k == 'p':
            (f, x), (g, z) = s.linear(r[1]), s.linear(r[2])
            if x != z: raise Bad('product of inequalities of different sides')
            out = {}
            for a, u in f.items():
                for b, v in g.items():
                    if s.side[a] != x or s.side[b] != x: raise Bad('point on the wrong side')
                    out = addrow(out, {n: M_(M_(u, v), pp) for n, pp in s.y(a, b).items()})
            st = True
        elif k == 'P':
            out = qq(s.lin1(r[1]), s.lin1(r[2])); st = True
        elif k == 'C':
            _, a, b = r
            if a == b or not (s.side[a] == -1 or s.side[b] == -1 or s.on_cross(a, b) or s.compared(a, b)): raise Bad('C row without a vector inside the sphere in the plane')
            out = addrow(qq(s.Q(a, b), s.Q(a, b)), qq(s.Q(a, a), s.Q(b, b)), -1); st = True
        elif k == 'F':
            _, x, u, a, v, b = r
            if s.side[x] != 1 or a not in (1, -1) or b not in (1, -1) or x in (u, v): raise Bad('bad F row')
            if not any(s.fut_proj(x, u, z * a) and s.fut_proj(x, v, z * b) for z in (1, -1)): raise Bad('F row: projections not in one nappe')
            out = addrow(qq(s.Q(u, x), s.Q(x, v), a * b), qq(s.Q(x, x), s.Q(u, v), a * b), -1); st = True
        else: raise Bad(f'row kind {k} not accepted by this checker')
        s.cache[r] = (out, st); return s.cache[r]

    def fut_proj(s, x, t, c):
        """the projection of c X_t along X_x lies in the future nappe of the complement of X_x"""
        if s.side[t] == -1: return s.cs['fut'][t] == c
        return any((t, c, x, z) in s.rel or (x, z, t, -c) in s.rel for z in (1, -1))

    def lin1(s, f):
        if f[0] == 's': return s.Q(f[1], f[1], s.side[f[1]])
        if f[0] == 'l':
            _, a, b, sg = f
            if not s.known(a, b, sg, order=True): raise Bad('sign of Q(X,Y) not known')
            return s.Q(a, b, sg)
        raise Bad('no linear row')


def T(x): return tuple(int(c) for c in x)


def name(r):
    k = r[0]
    if k in ('p', 'P'): return (k, name(r[1]), name(r[2]))
    if k == 'C': return (k, T(r[1]), T(r[2]))
    if k == 'F': return (k, T(r[1]), T(r[2]), r[3], T(r[4]), r[5])
    if k == 'T2':
        Pt = tuple(T(x) for x in r[1]); L = tuple((a, tuple(m), c) for a, m, c in r[2])
        if len(r) != 3 or not L or any(type(a) is not int or not 0 <= a < len(Pt) or len(m) != 4 or any(type(v) is not int or v < 0 for v in m) or type(c) is not int for a, m, c in L): raise Bad('bad T2')
        return (k, Pt, L)
    if k in ('d', 'r'): return (k, T(r[1]), T(r[2]), T(r[3]), T(r[4]))
    if k in ('s', 't'): return (k, T(r[1]))
    if k in ('l', 'c', 'n', 'o'): return (k, T(r[1]), T(r[2]), r[3])
    raise Bad(f'unknown row kind {k}')


def flip(r):
    """the same row in the mirror case (plane 5 written with the opposite sign: X_t with 5 in t changes its sign)"""
    k = r[0]
    if k in ('l', 'c', 'n', 'o'): return (k, r[1], r[2], r[3] * (-1) ** ((5 in r[1]) + (5 in r[2])))
    if k in ('p', 'P'): return (k, flip(r[1]), flip(r[2]))
    if k == 'F': return (k, r[1], r[2], r[3] * (-1) ** (5 in r[2]), r[4], r[5] * (-1) ** (5 in r[4]))
    return r


class Pullback:
    def __init__(s, M):
        s.M = M; s.L = [{tuple(int(c == j) for c in range(4)): M[i][j] for j in range(4) if M[i][j]} for i in range(4)]; s.P = {}

    def mono(s, e):
        if e not in s.P:
            i = next((i for i in range(4) if e[i]), None)
            s.P[e] = FR.ONE if i is None else M_(s.mono(tuple(v - (n == i) for n, v in enumerate(e))), s.L[i])
        return s.P[e]

    def poly(s, p):
        out = {}
        for e, c in p.items():
            for a, v in s.mono(e).items():
                t = out.get(a, 0) + c * v
                if t: out[a] = t
                else: out.pop(a, None)
        return out

    def row(s, R):
        out = {}
        for k, p in R.items():
            q = s.poly(p)
            if q: out[k] = q
        return out


def half(M, i, j, side, p=1, q=1):
    a = j if side == 0 else i
    return tuple(tuple(p * r[i] + q * r[j] if n == a else v for n, v in enumerate(r)) for r in M)


ID = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))


def leaves(entry):
    out = []
    def walk(t, M, depth):
        if type(t) is not dict or depth > 64: raise Bad('bad tree')
        if 'split' in t:
            sp = t['split']
            if type(sp) is not list or len(sp) not in (2, 4) or any(type(v) is not int for v in sp): raise Bad('bad split')
            i, j = sp[:2]; p, q = sp[2:] if len(sp) == 4 else (1, 1)
            if not (0 <= i < j <= 3 and p > 0 and q > 0) or type(t.get('parts')) is not list or len(t['parts']) != 2: raise Bad('bad split')
            for x, y in enumerate(t['parts']): walk(y, half(M, i, j, x, p, q), depth + 1)
            return
        C = [(name(r), tuple(m)) for r, L in t['rows'] for m in L]
        if not C or len(set(C)) != len(C) or any(len(m) != 4 or any(type(v) is not int or v < 0 for v in m) for _, m in C): raise Bad('bad leaf')
        if not any(r[0] != 'T2' for r, _ in C): raise Bad('a leaf without a strict row')
        out.append((M, C))
    walk(entry.get('tree', entry), ID, 0)
    return out


def leaf_system(case, M, C, mirror):
    """{(unknown, monomial): [(column, int)]} for g = M h"""
    PB = Pullback(M); E = {}; ycache = {}
    for n, (r, m) in enumerate(C):
        rr = flip(r) if mirror else r
        if rr[0] == 'T2':
            _, Pt, L = rr; coef = {}
            for a, mm, c in L: coef.setdefault(a, {}); coef[a][mm] = coef[a].get(mm, 0) + c
            coef = {a: {e: c for e, c in v.items() if c} for a, v in coef.items()}
            row = {}
            for i in coef:
                for j in coef:
                    a, b = Pt[i], Pt[j]
                    key = (min(a, b), max(a, b))
                    if key not in ycache: ycache[key] = PB.row(case.y(a, b))
                    w = M_(coef[i], coef[j])
                    row = addrow(row, {u: M_(w, p) for u, p in ycache[key].items()})
        else:
            R, st = case.row(rr); row = PB.row(R)
        for u, p in row.items():
            for e, c in p.items():
                E.setdefault((u, tuple(a + b for a, b in zip(e, m))), []).append((n, c))
    return E


def check_case(case, entries, mirror):
    """True when one of the certificate entries (each a list of leaves) refutes the case; with the reason"""
    why = []
    for entry in entries:
        try:
            L = leaves(entry); ok = True
            for M, C in L:
                Mm = M[::-1] if mirror else M
                E = leaf_system(case, Mm, C, mirror)
                m, reason = linalg.positive_kernel(E, len(C))
                if m is None: ok = False; why.append(reason); break
            if ok: return True, 'ok'
        except Bad as e: why.append(str(e))
    return False, '; '.join(why) or 'no certificate'


def verify(i, D, A, log=print):
    if D.get('id') != i or D.get('class') != 'tangent' or not D.get('parts'): return False, 'header'
    res = []
    for q in D['parts']:
        p = q['perm']
        if sorted(p) != list(range(6)): return False, 'bad permutation'
        mine = CS.enumerate_cases(A, p); keys = {}
        byot = {}
        for d in q['cases']: byot.setdefault((tuple(d['order']), tuple(d['tau'])), []).append(d)
        for order, tau, ch, cs in mine:
            k = cs['key']
            if keys.get(k) is False: continue
            ok, why = False, 'no entry'
            try:
                case = Case(order, cs)
            except Bad as e:
                keys[k] = False; continue
            direct = byot.get((tuple(order), tuple(tau)), [])
            mirror = byot.get((tuple(order)[::-1], tuple(tau)[:5] + (-tau[5],)), [])
            if direct: ok, why = check_case(case, direct, False)
            if not ok and mirror: ok, why2 = check_case(case, mirror, True); why = why + ' | mirror: ' + why2
            keys[k] = keys.get(k, True) and ok
            log(f'  perm {"".join(map(str, p))} case {order} {tau} {ch} key {"".join("+" if x > 0 else "-" for x in k)}: {"refuted" if ok else "OPEN (" + why[:200] + ")"}')
        res.append(keys)
    allkeys = set(res[0])
    open_ = [k for k in allkeys if not any(keys.get(k, True) for keys in res)]
    return (not open_), f'{len(allkeys)} keys, {len(open_)} open'


if __name__ == '__main__':
    ids = [int(l.split()[1] if len(l.split()) > 1 else l) for l in sys.stdin if l.strip()]
    codes = arr.read_codes(DATA, ids); good = 0
    for i in ids:
        t0 = time.time(); A = arr.Arrangement(codes[i]).cxs()
        try:
            with gzip.open(f'{CERTDIR}/{i}.json.gz', 'rt') as f: D = json.load(f)
            ok, why = verify(i, D, A, log=lambda s: print(s, file=sys.stderr, flush=True))
        except Exception as e:
            import traceback; traceback.print_exc(); ok, why = False, f'{type(e).__name__}: {e}'
        print(i, 'CONFIRMED' if ok else 'NOT CONFIRMED', why, f'{time.time() - t0:.1f}s', flush=True); good += ok
    print('tanchk:', good, 'of', len(ids), 'confirmed', file=sys.stderr)
