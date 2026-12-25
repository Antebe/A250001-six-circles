"""tanverify: exact check of tangent-length certificates (certs/tangent/<id>.json.gz, written by explore/fresh/tangent/tanjoin.py).

Setting (as in prodverify.py).  A drawing is a quadric Q (10 coefficients) and six planes, planes 0..3 the coordinate planes, plane 4 (1,1,1,1), plane 5 = H5(order) g with four gaps g > 0; it lies in one of the
enumerated cases (order, tau, bits), and its case has a key that does not depend on the gauge.  X_abc: the common point of the planes a, b, c, a vector of polynomials in g.  The sphere is Q = 0; the case says
of a triple point whether it is outside (Q > 0) or inside (Q < 0).  Put  t_X = sqrt |Q(X, X)|  (outside: the length of the tangents from X) and  y_XY = t_X t_Y  for two points on the same side.
The rows.  Each is > 0 at every drawing of the case:
  s X          w Q(X, X),  w = 1 outside, -1 inside
  l X Y s      s Q(X, Y),  when the case has this row; or when X, Y lie on the same side on the line of a crossing pair and every position of the two zeros of Q on this line that agrees with the case gives the sign s
  c X Y s      s Q(X, Y) - y_XY,  X, Y on the same side on the line e of a crossing pair, s the sign of Q(X, Y) as in l:  Q has the signature (1, 1) on e, so Q(X, Y)^2 > Q(X, X) Q(Y, Y)
  n X Y s      y_XY + s Q(X, Y),  X, Y on the line of a pair that does not cross:  Q is positive definite there, Cauchy-Schwarz
  o X Y s      s Q(X, Y) - y_XY,  X, Y outside and s_X X > s_Y Y or s_Y Y > s_X X for signs with s_X s_Y = s,  ">" the order below; X, Y need not have a common line
  i X Y s      s Q(X, Y) - y_XY,  X, Y inside and the case has the row s Q(X, Y) > 0:  two independent vectors with Q < 0 satisfy Q(X, Y)^2 > Q(X, X) Q(Y, Y); two different triple points are independent, the minors are not 0
  p f g        the product of two of the following linear inequalities, written with y_XY = t_X t_Y and t_X^2 = w Q(X, X) (all points on the same side):
     t X          t_X > 0
     d e X Y Z    |XY| t_Z < |YZ| t_X + |XZ| t_Y  on the line e of a pair that does not cross (triangle inequality of the norm sqrt Q);  |XY| Z = +-|YZ| X +- |XZ| Y, the coefficients: 4 x 4 minors of the planes
     r e X Y Z    |XY| t_Z > |YZ| t_X + |XZ| t_Y  on the line e of a crossing pair, when  Z = u X + v Y  with  u v w s > 0,  s the sign of Q(X, Y) (row c):  Q(Z, Z) = u^2 Q(X, X) + v^2 Q(Y, Y) + 2 |u v Q(X, Y)| (up to w)
The order.  On the line of every crossing pair the case names inner points: a triple point c X inside, or the chord points P' + z R' (z > 0 a lens parameter), c = +-1 and P' = +-P, R' = +-R fixed; it has the row -Q(u, v) > 0 for any
two of them, so all of them lie in one nappe, called the future.  For vectors x, y with Q > 0:  x > y  when  x = m y + b  with m > 0 and b in the open future cone.  Then  Q(x, y) > t_x t_y:  on the segment from m y to x the form Q is
positive (concave, positive at both ends), and two vectors with Q > 0 in the plane of y and b, where Q has the signature (1, 1), satisfy |Q(x, y)| >= t_x t_y, with > when they are independent (x and m y differ by b, Q(b, b) < 0, so x is no multiple of y).  ">" is transitive (the cone is convex),
and x > y gives -y > -x.  Start: an inner point u = a X + b Y on a crossing line, X, Y outside, a, b != 0 with constant signs:  sign(a) X = (u + |b| (-sign(b) Y)) / |a|  >  -sign(b) Y.  The rows o use the transitive closure.
The minors are polynomials in g whose coefficients have one sign (checked), so their absolute values are polynomials with coefficients > 0.
Certificate of a case: integers m > 0 and monomials g^a with  sum m g^a row = 0  identically in the ten coefficients of Q, the y_XY and g.  At a drawing the left side is > 0: the case has no drawing.
The file stores the rows and monomials only; they determine the m up to a common factor, which are computed here (python-flint) and then checked with integer arithmetic.
The mirror case (gaps in reversed order, orientation of plane 5 reversed) is checked with the mirrored certificate.  An arrangement is refuted when every key is refuted in some gauge (all cases of the key).
Checked here from the arrangement alone: the enumeration of the cases (chi.cases, as for all certificates), that every row is one of those above, the identities.
Prints "6 <id> tangent" for every verified id (stdout), diagnostics on stderr.      usage: tanverify.py < ids      env CERTDIR"""
import sys, os, json, gzip, itertools
from math import lcm
sys.path[:0] = ['.', 'work_qlp']; import hyp_lp, subdiv, qlp, chi, prodverify as PV, flint
if not __debug__: raise SystemExit('tanverify: python -O removes the assertions, run without it')
CERTDIR = os.environ.get('CERTDIR', '../certs/tangent'); TRI = list(itertools.combinations(range(6), 3)); POINT = (3, 5, 7, 11); C1 = {(0, 0, 0, 0): 1}
val = lambda p, g=POINT: sum(c * g[0] ** e[0] * g[1] ** e[1] * g[2] ** e[2] * g[3] ** e[3] for e, c in p.items())
scal = lambda p, f: {e: f * c for e, c in p.items()}
sign = lambda v: (v > 0) - (v < 0)


class Bad(Exception): pass


class Rows:
    """the rows of a case, built when they are asked for"""
    def __init__(s, order, rows, cross):
        s.H = PV.planes(order, subdiv.I4); s.X = {t: PV.cofactor([s.H[c] for c in t]) for t in TRI}; s.lin, _ = PV.valid_rows(rows); s.cross = cross; s.side = {}; s.F = {}; s.lines = {}; s.raw = rows; s.rel = None
        for sg, a, b in s.lin:
            if a == b:
                if s.side.setdefault(a, sg) != sg: raise Bad('a point on both sides')

    def minor(s, S):
        d = PV.det4([s.H[c] for c in S]); sg = {v > 0 for v in d.values()}
        if len(sg) != 1: raise Bad('a minor without constant sign')
        return {e: abs(v) for e, v in d.items()}

    def q(s, a, b, f=1): return {('Q', n): scal(p, f) for n, p in enumerate(PV.qrow(s.X[a], s.X[b])) if p}

    def y(s, a, b):
        """t_a t_b in the unknowns"""
        if a not in s.side or s.side.get(a) != s.side.get(b): raise Bad('points on different sides')
        return s.q(a, a, s.side[a]) if a == b else {('y', *min((a, b), (b, a))): C1}

    def line(s, e):
        """(the four triple points of the line of the pair e, {(X, Y): sign of Q(X, Y)} that all positions of the zeros have in common (crossing pairs only))"""
        if e not in s.lines:
            Z = [t for t in TRI if set(e) <= set(t)]; V = {t: [val(p) for p in s.X[t]] for t in Z}; i, j = next((i, j) for i, j in itertools.combinations(range(4), 2) if V[Z[0]][i] * V[Z[1]][j] != V[Z[0]][j] * V[Z[1]][i])
            w = lambda a, b: V[a][i] * V[b][j] - V[a][j] * V[b][i]                                           # orientation on the line in two coordinates; all combinatorial data are constant for g > 0 because the minors have constant signs
            o = w(Z[0], Z[1]); hs = lambda t: sign(w(Z[0], t)) * sign(o) if t != Z[0] else 1                  # representatives hs(t) V(t) in the half plane that begins with Z[0]: sorted by angle they run through the projective line once
            import functools; W = [Z[0]] + sorted(Z[1:], key=functools.cmp_to_key(lambda a, b: -sign(w(a, b) * hs(a) * hs(b) * sign(o)))); M = None
            if e in s.cross:
                for p, r in itertools.combinations_with_replacement(range(4), 2):                                  # the zeros lie in the gaps p and r (gap k: between W[k] and W[k + 1], gap 3: between W[3] and -W[0])
                    A = [W[k] for k in range(4) if p < k <= r]; B = [W[k] for k in range(4) if not p < k <= r]     # the points on the two arcs; on the arc B the representatives after gap r change their sign
                    f = {t: hs(t) * (-1 if t in B and W.index(t) > r else 1) for t in Z}
                    for sa in (1, -1):                                                                             # sa: the side of A
                        if any(s.side.get(t, x) != x for L, x in ((A, sa), (B, -sa)) for t in L): continue
                        N = {(a, b): f[a] * f[b] * x for L, x in ((A, sa), (B, -sa)) for a, b in itertools.combinations(sorted(L), 2)}      # on an arc without zeros Q(f_a a, f_b b) has the sign of the side
                        if any(a != b and (a, b) in N and N[a, b] != sg for sg, a, b in s.lin): continue
                        M = N if M is None else {k: v for k, v in M.items() if N.get(k) == v}
                if M is None: raise Bad('no position of the zeros on a crossing line')
            s.lines[e] = Z, M
        return s.lines[e]

    def sgn(s, a, b, crossing=False):
        """the sign of Q(X_a, X_b) or None"""
        a, b = min((a, b), (b, a)); L = [e for e in s.cross if set(e) <= set(a) & set(b)]
        for e in L:
            v = s.line(e)[1].get((a, b))
            if v: return v
        return None if crossing else next((sg for sg, x, y in s.lin if (x, y) == (a, b)), None)

    def front(s):
        """the order: {(X, s_X, Y, s_Y)} with s_X X > s_Y Y"""
        if s.rel is None:
            for S in itertools.combinations(range(6), 4): s.minor(S)                                              # constant signs: the coefficients a, b below are quotients of minors
            one = lambda v: len(v) in (1, 2) and v[0][0] == -1 and all(z[2] in (1, -1) for z in v) and (len(v) == 1 or type(v[1][0]) is int and v[1][0] >= 0)
            I = [v for sg, v, w in s.raw if sg == -1 and v == w and one(v)]; have = {frozenset((v, w)) for sg, v, w in s.raw if sg == -1}; R = set(); V = {t: [val(p) for p in s.X[t]] for t in TRI}
            if any(v != w and frozenset((v, w)) not in have for v in I for w in I): raise Bad('inner points without a common nappe')
            for e in s.cross:
                Z = [t for t in TRI if set(e) <= set(t)]; i, j = next((i, j) for i, j in itertools.combinations(range(4), 2) if V[Z[0]][i] * V[Z[1]][j] != V[Z[0]][j] * V[Z[1]][i]); w = lambda a, b: V[a][i] * V[b][j] - V[a][j] * V[b][i]
                for u in (u for u in I if all(tuple(z[1]) in Z for z in u)):
                    for x, y in itertools.combinations([t for t in Z if s.side.get(t) == 1], 2):                        # w(x, y) p = w(p, y) x + w(x, p) y  for the points p of the line
                        a = {sign(z[2] * w(tuple(z[1]), y) * w(x, y)) for z in u} - {0}; b = {sign(z[2] * w(x, tuple(z[1])) * w(x, y)) for z in u} - {0}
                        if len(a) == len(b) == 1: a, b = a.pop(), b.pop(); R |= {(x, a, y, -b), (y, b, x, -a)}
            while True:
                N = {(x, a, z, c) for x, a, y, b in R for y2, b2, z, c in R if (y, b) == (y2, b2)} - R
                if not N: break
                R |= N
            s.rel = R
        return s.rel

    def linear(s, f):
        """a linear inequality in the t: ({point: polynomial}, side)"""
        if f[0] == 't':
            if f[1] not in s.side: raise Bad('t without side')
            return {f[1]: C1}, s.side[f[1]]
        k, e, a, b, c = f
        if len(e) != 2 or not 0 <= e[0] < e[1] <= 5: raise Bad('bad pair')                                              # cross holds sorted pairs
        Z, M = s.line(e)
        if k not in ('d', 'r') or len({a, b, c}) != 3 or not {a, b, c} <= set(Z): raise Bad('bad triangle row')
        m = lambda x, y: s.minor(tuple(sorted(set(x) | set(y)))); ab, bc, ac = m(a, b), m(b, c), m(a, c)
        u = next((u for u in itertools.product((1, -1), repeat=2) if all(val(ab) * val(z) == u[0] * val(bc) * val(x) + u[1] * val(ac) * val(y) for x, y, z in zip(s.X[a], s.X[b], s.X[c]))), None)
        if u is None or any(PV.padd(PV.padd(PV.pmul(ab, z), PV.pmul(bc, x), -u[0]), PV.pmul(ac, y), -u[1]) for x, y, z in zip(s.X[a], s.X[b], s.X[c])): raise Bad('relation of three points')
        if (e in s.cross) != (k == 'r'): raise Bad('wrong kind of line')
        if k == 'd': return {c: scal(ab, -1), a: bc, b: ac}, 1                                                      # disjoint line: all its points are outside
        if a not in s.side or not s.side[a] == s.side.get(b) == s.side.get(c) or u[0] * u[1] * (M.get((min(a, b), max(a, b))) or 0) * s.side[a] != 1: raise Bad('reversed triangle inequality without its condition')
        return {c: ab, a: scal(bc, -1), b: scal(ac, -1)}, s.side[a]

    def get(s, r):
        """{unknown: polynomial} of a row"""
        if r in s.F: return s.F[r]
        k = r[0]
        if k == 's': out = s.y(r[1], r[1])
        elif k == 'p':
            (f, x), (g, y) = s.linear(r[1]), s.linear(r[2]); out = {}
            if x != y: raise Bad('product of inequalities of different sides')
            for a, u in f.items():
                for b, v in g.items():
                    if s.side.get(a) != x or s.side.get(b) != x: raise Bad('a point of a disjoint line without the row that it is outside')
                    for n, z in s.y(a, b).items(): out[n] = PV.padd(out.get(n, {}), PV.pmul(PV.pmul(u, v), z))
        else:
            _, a, b, sg = r
            if a == b or a not in s.X or b not in s.X or sg not in (1, -1): raise Bad('bad row')
            if k == 'l':
                if (sg, *min((a, b), (b, a))) not in s.lin and s.sgn(a, b, True) != sg: raise Bad('sign of Q(X, Y)')
                out = s.q(a, b, sg)
            elif k == 'c':
                if s.sgn(a, b, True) != sg: raise Bad('sign of Q(X, Y) on a crossing line')
                out = {**s.q(a, b, sg), **{n: scal(z, -1) for n, z in s.y(a, b).items()}}
            elif k == 'n':
                e = set(a) & set(b)
                if len(e) != 2 or tuple(sorted(e)) in s.cross: raise Bad('no common line of a pair that does not cross')
                if s.side.get(a) != 1 or s.side.get(b) != 1: raise Bad('a point of a disjoint line without the row that it is outside')
                out = {**s.q(a, b, sg), **s.y(a, b)}
            elif k == 'o':
                if s.side.get(a) != 1 or s.side.get(b) != 1 or not any((a, x, b, x * sg) in s.front() or (b, x, a, x * sg) in s.front() for x in (1, -1)): raise Bad('points that the order does not compare')
                out = {**s.q(a, b, sg), **{n: scal(z, -1) for n, z in s.y(a, b).items()}}
            elif k == 'i':
                if s.side.get(a) != -1 or s.side.get(b) != -1 or (sg, *min((a, b), (b, a))) not in s.lin: raise Bad('two points inside without the sign of Q(X, Y)')
                out = {**s.q(a, b, sg), **{n: scal(z, -1) for n, z in s.y(a, b).items()}}
            else: raise Bad('unknown row')
        s.F[r] = {n: z for n, z in out.items() if z}; return s.F[r]


def name(r):
    """a row name of the file (nested lists, a triple point as '025') as tuples"""
    T = lambda x: tuple(int(c) for c in x); k = r[0]
    if k == 'p': return ('p', name(r[1]), name(r[2]))
    if k in ('d', 'r'): return (k, T(r[1]), T(r[2]), T(r[3]), T(r[4]))
    return (k, T(r[1])) if k in ('s', 't') else (k, T(r[1]), T(r[2]), r[3])


def flip(r):
    """the row of the mirror case: a triple point of plane 5 changes its sign"""
    if r[0] in ('l', 'c', 'n', 'o', 'i'): return (*r[:3], r[3] * (-1) ** ((5 in r[1]) + (5 in r[2])))
    return r


def system(R, C):
    """{(unknown, monomial): [(number of the column, integer)]} of the columns (row, monomial)"""
    E = {}
    for n, (r, m) in enumerate(C):
        for k, p in R.get(r).items():
            for e, c in p.items(): E.setdefault((k, e[0] + m[0], e[1] + m[1], e[2] + m[2], e[3] + m[3]), []).append((n, c))
    return E


def holds(E, m): return min(m) > 0 and all(sum(c * m[n] for n, c in L) == 0 for L in E.values())


def multipliers(E, n):
    """the positive solution of the system (unique up to a factor), or None; its properties are tested by holds()"""
    q = 2 ** 61 - 1; L = list(E.values()); A = flint.nmod_mat(n, len(L), q); D = [[0] * n for _ in L]
    for j, l in enumerate(L):
        for a, c in l: A[a, j] = (int(A[a, j]) + c) % q; D[j][a] += c
    A, rk = A.rref(); piv = []; j = 0
    if rk != n - 1: return None
    for a in range(rk):
        while int(A[a, j]) == 0: j += 1
        piv.append(j)
    if n == 1: return [1]
    x = flint.fmpz_mat([D[j][:-1] for j in piv]).solve(flint.fmpz_mat([[-D[j][-1]] for j in piv])); x = [x[a, 0] for a in range(n - 1)]; d = lcm(*[int(v.q) for v in x]); return [int(v.p) * (d // int(v.q)) for v in x] + [d]


def part(A0, p, D):
    """one gauge (permutation p): (error, None) or (None, {key: all its cases refuted}) over the keys of all cases of this gauge (as prodverify.verify_part)"""
    if sorted(p) != list(range(6)): return 'bad permutation', None
    A = dict(A0); A['C'] = {p[c]: L for c, L in A0['C'].items()}; A['X'] = {v: (p[a], p[b]) for v, (a, b) in A0['X'].items()}; A['S'] = {(v, p[o]): s for (v, o), s in A0['S'].items()}
    T = qlp.tdata(A); chi.MIXED = True; cs = list(chi.cases(A, T)); cross = {tuple(sorted(ab)) for ab in A['X'].values()}
    if cross != set(T['pairs']) or any(sum(tuple(sorted(ab)) == c for ab in A['X'].values()) != 2 for c in cross): return 'crossing pairs', None
    index = {(tuple(o), tuple(t), tuple(b)): n for n, (o, t, b, _, _) in enumerate(cs)}; good = {}
    if len(index) != len(cs): return 'repeated case in the enumeration', None
    for d in D:
        n = index.get((tuple(d['order']), tuple(d['tau']), tuple(d['bits'])))
        if n is None: return 'a case that is not in the enumeration', None
        C = [(name(r), tuple(m)) for r, L in d['rows'] for m in L]; o, t, b, _, rows = cs[n]
        if not C or len(set(C)) != len(C) or any(len(m) != 4 or any(type(v) is not int or v < 0 for v in m) for _, m in C): return 'bad certificate', None
        mi = index.get((tuple(o)[::-1], tuple(t)[:5] + (-t[5],), tuple(b))); m = None
        for k, C2 in ((n, C), (mi, [(flip(r), a[::-1]) for r, a in C])):
            if k is None or k in good: continue
            if not PV.frame_agrees(cs[k][0]): return 'frame convention mismatch', None
            try: E = system(Rows(cs[k][0], cs[k][4], cross), C2)
            except Bad as e:
                if k == n: return f'case {n}: {e}', None
                continue
            if m is None: m = multipliers(E, len(C))
            if m is None or not holds(E, m):
                if k == n: return f'case {n}: the identity has no positive solution', None
                continue
            good[k] = max(len(str(v)) for v in m)
    keys = {}
    for n, (o, t, b, _, _) in enumerate(cs): k = PV.case_key(o, t, p); keys[k] = keys.get(k, True) and n in good
    return None, keys


def verify(i, A):
    """error text or None"""
    try:
        with gzip.open(f'{CERTDIR}/{i}.json.gz', 'rt') as f: D = json.load(f)
    except Exception: return 'no readable certificate file'                    # also zlib.error, RecursionError
    if type(D) is not dict or D.get('id') != i or D.get('class') != 'tangent' or not D.get('parts'): return 'id / class mismatch'
    subdiv.VSPLIT = 0; res = []
    for q in D['parts']:
        err, keys = part(A, q['perm'], q['cases'])
        if err: return err
        res.append(keys)
    if not res[0]: return 'no cases'
    return 'a key is not refuted' if any(not any(keys.get(k, True) for keys in res) for k in res[0]) else None


if __name__ == '__main__':
    ids = [int(l) for l in sys.stdin if l.strip()]; B = hyp_lp.blocks(ids, 6); bad = 0
    for i in ids:
        try: err = verify(i, B[i])
        except Exception as e: err = f'{type(e).__name__}: {e}'
        if err: bad += 1; print(i, 'NOT verified:', err, file=sys.stderr)
        else: print(6, i, 'tangent', flush=True)
    sys.exit(bad > 0)
