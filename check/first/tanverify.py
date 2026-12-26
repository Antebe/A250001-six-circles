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
Rows in the 55 products of the ten coefficients of Q (unknowns of their own, T_X = Q(X, X); no tangent lengths):
  P f g          the product of two linear rows;  f, g = s X | l X Y s, the sign of Q(X, Y) as in s and l, or from a row o (Q(X, Y) has the sign s when s Q(X, Y) > t_X t_Y)
  C X Y          Q(X, Y)^2 - T_X T_Y,  X != Y, when the plane of X and Y contains a vector with Q < 0 (so Q has the signature (1, 1) on it): X or Y inside, or X, Y on the line of a crossing pair, or compared by the order (it contains b)
  N X Y          T_X T_Y - Q(X, Y)^2,  X, Y on the line of a pair that does not cross:  Q is positive definite there
  F X U a V b    Q(a U, X) Q(X, b V) - T_X Q(a U, b V),  X outside, a U and b V, or -a U and -b V, in the set F(X): future lifts of inside points; s Y with s Y > X or s Y > -X; -s Y with X > s Y or -X > s Y.  Let p be the projection to the Q-orthogonal complement X' of X, of signature (2, 1).
                 For z in the open future cone Q(p z, p z) = Q(z, z) - Q(z, X)^2 / T_X < 0; the images of this convex cone are a convex set without 0 in the cone Q < 0 of X', so they lie in one nappe.  s Y = +-m X + z gives p(s Y) = p(z), and
                 +-X = m s Y + z gives p(-s Y) = p(z) / m.  Two vectors of one open nappe have Q(p u, p v) < 0, and Q(p u, p v) = Q(u, v) - Q(u, X) Q(X, v) / T_X.
  V U X Y s      Q(U, v)^2 - T_U Q(v, v) >= 0  with v = X + s Y (any vector), U inside:  clear for Q(v, v) >= 0, else the reversed Cauchy-Schwarz inequality.  Not strict: a certificate needs a row of another kind.
Rows with squares, written in the coordinates h of a leaf (see below; h = g without a subdivision).  They are not strict either:
  Q2 U [[a, m, c], ...]        Q(U, v)^2 - T_U Q(v, v) >= 0  as in V for any vector v of R^4 whose coordinates are polynomials:  v_a = sum c h^m, integers c
  T2 [X_0, X_1, ...] [[k, m, c], ...]      (sum c h^m t_X_k)^2 >= 0  for points X_k on the same side, multiplied out with y_XY = t_X t_Y and t_X^2 = w Q(X, X)
Rows in the 220 products of three coefficients of Q (unknowns of their own); f a linear row s | l as in P:
  M f r                        f times a row r of the kinds P, C, N, F:  both factors are > 0
  C2 U f [[a, m, c], ...]      f times the row Q2 of U and v:  >= 0, not strict
  A2 [a, b, ...] [[k, m, c], ...]      -n adj(Q) n = det [[Q, n], [n, 0]] >= 0  for n = sum c h^m n_k, a combination of the planes a, b, ... of the arrangement (n_k: the coefficients of the k-th plane of the list).  The list is a crossing pair or the three planes of an
                               inside triple point, so all these planes contain a common vector x with Q(x, x) < 0.  Q has the signature (2, 1) on the plane n x = 0 (n != 0), its determinant there is < 0, and it is n adj(Q) n up to a positive factor.  Not strict (n = 0 is possible)
Certificate of a case: integers m > 0 and monomials g^a with  sum m g^a row = 0  identically in the ten coefficients of Q, the y_XY, the products of two and of three coefficients and g.  At a drawing the left side is > 0: the case has no drawing.
Subdivision: instead of one identity a case can have a binary tree.  A node is a cone g = M h, h > 0 (root: M = 1; columns of M: the rays v_1 .. v_4); the split (i, j, p, q) with integers p, q > 0 (left out: 1, 1) replaces v_j or v_i by p v_i + q v_j.  g = sum h_k v_k lies in the first half when h_i / p > h_j / q
(then g = (h_j / q) (p v_i + q v_j) + (h_i - p h_j / q) v_i + ...), in the second when h_i / p < h_j / q; equality can be avoided, since the drawings of a case are an open set (all conditions are strict).  A leaf has an identity in h: the rows with g = M h, monomials h^a.
Boxes: instead of one tree a case can have 14 trees of boxes ("boxes").  The four gaps are the inner nodes of a binary tree in their order in which no child is larger than its parent (the largest gap is the root, the same on both sides of it); gaps that are all different, which
can be assumed as above, belong to exactly one of the 14 binary trees.  For the three edges e of the tree let x_e = (gap of the child) / (gap of the parent), 0 < x_e < 1.  A small change of the drawing also makes every x_e different from the finitely many bounds of the boxes.  Plane 5 = H5 g is the same plane for all multiples of g, so the gap of the root can be 1:  g_i = the product of
the x_e on the path from the root to i, and every row is a polynomial in x; common powers of the x_e are left out.  A box lo_e < x_e < hi_e (root: 0 .. 1) is cut along one edge e at lo_e + (hi_e - lo_e) p / q (split: [e, p, q], 0 < p < q, or e for the middle) or has an identity:  the sum over (row, j) of  m (hi - x)^(D - n - j) (x - lo)^j row(x)  is 0,
m > 0, the powers are products over e; n: the degree of the row in x, D: the degree of the leaf.  Rows with squares on a box, with a vector of polynomials v_a = x^(-s_a) sum c (hi - x)^(d_a - j) (x - lo)^j:
  D r m r' m'      (m r + m' r') / x^k  for two strict rows r, r' of the kinds s, l, P, C, N, F, D, written in x without common powers of the x_e and without a common integer factor, and two polynomials m, m' in x, [[exponents, coefficient], ...],
                   with coefficients > 0:  a sum of products of positive numbers;  x^k: the common powers of the x_e, which are divided out (at a face x_e = 0 of the cube the two products cancel when k_e > 0).  In a row P on a box the two linear rows, in a row M and in squares C2 the linear row, can be rows D of linear rows
  Q2 U [[a, s, d, [[j, c], ...]], ...] w       (hi - x)^w1 (x - lo)^w2 (Q(U, v)^2 - T_U Q(v, v)) >= 0;     C2, A2 in the same way (hi and lo with the denominators cleared; w: [[w1, w2] for every edge])
The file stores the rows and monomials only; they determine the m up to a common factor, which are computed here (python-flint) and then checked with integer arithmetic.
The mirror case (gaps in reversed order, orientation of plane 5 reversed) is checked with the mirrored certificate.  An arrangement is refuted when every key is refuted in some gauge (all cases of the key).
Checked here from the arrangement alone: the enumeration of the cases (chi.cases, as for all certificates), that every row is one of those above, the identities.
Prints "6 <id> tangent" for every verified id (stdout), diagnostics on stderr.      usage: tanverify.py < ids      env CERTDIR"""
import sys, os, json, gzip, itertools
from math import gcd, lcm
from fractions import Fraction
sys.path[:0] = ['.', 'work_qlp']; import hyp_lp, subdiv, qlp, chi, prodverify as PV, flint
try: import kernel
except ImportError: kernel = None                                                          # only for the speed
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
            s.rel, s.inner = R, I
        return s.rel

    def known(s, a, b, sg):
        """the sign of Q(X_a, X_b) is sg at every drawing of the case (a row l, o or i)"""
        if a == b or a not in s.X or b not in s.X or not unit(sg): raise Bad('bad row')
        return (sg, *min((a, b), (b, a))) in s.lin or s.sgn(a, b, True) == sg or s.compared(a, b, sg)

    def compared(s, a, b, sg=0):
        """two outside points that the order compares (sg = 0: with any signs)"""
        return s.side.get(a) == s.side.get(b) == 1 and any((a, x, b, x * z) in s.front() or (b, x, a, x * z) in s.front() for x in (1, -1) for z in ((sg,) if sg else (1, -1)))

    def lin1(s, f):
        """a linear row in Q alone: {number of the coefficient: polynomial}"""
        if f[0] == 's':
            if f[1] not in s.side: raise Bad('point without side')
            a, b, sg = f[1], f[1], s.side[f[1]]
        elif f[0] == 'l':
            _, a, b, sg = f
            if not s.known(a, b, sg): raise Bad('sign of Q(X, Y)')
        else: raise Bad('no linear row')
        return {n[1]: p for n, p in s.q(a, b, sg).items()}

    def sym(s, *L):
        """sum c F G over the triples (c, F, G) of linear forms in the coefficients of Q"""
        out = {}
        for c, F, G in L:
            for m, u in F.items():
                for n, v in G.items(): k = ('QQ', min(m, n), max(m, n)); out[k] = PV.padd(out.get(k, {}), PV.pmul(u, v), c)
        return out

    def future(s):
        """{inside triple point X: c}: the lift c X lies in the future"""
        s.front(); return {tuple(v[0][1]): v[0][2] for v in s.inner if len(v) == 1}

    def quad(s, r):
        """the rows in the products of the coefficients of Q"""
        k = r[0]; f = lambda a, b: {n[1]: p for n, p in s.q(a, b).items()}
        if any(t not in s.X for t in (r[1:] if k in 'CN' else (r[1], r[2], r[4]) if k == 'F' else r[1:4] if k == 'V' else ())): raise Bad('bad row')
        if k == 'P': return s.sym((1, s.lin1(r[1]), s.lin1(r[2])))
        if k in 'CN':
            _, a, b = r; e = set(a) & set(b); on = len(e) == 2 and tuple(sorted(e)) in s.cross
            if a == b: raise Bad('bad row')
            if k == 'C' and not (on or -1 in (s.side.get(a), s.side.get(b)) or s.compared(a, b)): raise Bad('a plane without a known vector inside the sphere')
            if k == 'N' and (len(e) != 2 or on): raise Bad('no common line of a pair that does not cross')
            z = 1 if k == 'C' else -1; return s.sym((z, f(a, b), f(a, b)), (-z, f(a, a), f(b, b)))
        if k == 'F':
            _, x, u, a, v, b = r; F = s.future(); R = s.front()
            ok = lambda t, c: F.get(t) == c or any((t, c, x, z) in R or (x, z, t, -c) in R for z in (1, -1))               # c t in F(x)
            if s.side.get(x) != 1 or not unit(a) or not unit(b) or x in (u, v) or not any(ok(u, z * a) and ok(v, z * b) for z in (1, -1)): raise Bad('two vectors whose projections along X are not known to lie in one nappe')
            return s.sym((a * b, f(u, x), f(x, v)), (-a * b, f(x, x), f(u, v)))
        _, u, x, y, sg = r
        if s.side.get(u) != -1 or not unit(sg): raise Bad('bad row')
        fu, fx, fy = f(u, u), f(u, x), f(u, y); return s.sym((1, fx, fx), (1, fy, fy), (2 * sg, fx, fy), (-1, fu, f(x, x)), (-1, fu, f(y, y)), (-2 * sg, fu, f(x, y)))

    def cub(s, F, R, mul=PV.pmul):
        """a linear form times a row in the products of two coefficients"""
        out = {}
        for m, u in F.items():
            for (_, a, b), v in R.items(): k = ('QQQ', *sorted((m, a, b))); out[k] = PV.padd(out.get(k, {}), mul(u, v))
        return out

    def border(s, a, b):
        """det [[Q, n_a], [n_b, 0]] for the planes a and b:  - sum over i, j of n_b[i] n_a[j] times the cofactor (i, j) of Q"""
        E = [tuple(C1 if i == j else {} for i in range(4)) for j in range(4)]; q = [[next(n for n, p in enumerate(PV.qrow(x, y)) if p) for y in E] for x in E]; out = {}
        for i, j in itertools.product(range(4), repeat=2):
            w = PV.pmul(s.H[b][i], s.H[a][j]); I, J = ([x for x in range(4) if x != y] for y in (i, j))
            if not w: continue
            for p in itertools.permutations(range(3)): sg = (-1) ** (i + j + sum(p[x] > p[y] for x, y in ((0, 1), (0, 2), (1, 2)))); k = ('QQQ', *sorted(q[I[x]][J[p[x]]] for x in range(3))); out[k] = PV.padd(out.get(k, {}), w, -sg)
        return {k: {e: c for e, c in p.items() if c} for k, p in out.items() if any(p.values())}

    def bilinear(s, u, a, b):
        """Q(X_u, e_a) Q(X_u, e_b) - Q(X_u, X_u) Q(e_a, e_b) for the unit vectors e_a, e_b"""
        E = [tuple(C1 if i == j else {} for i in range(4)) for j in range(4)]; f = lambda x, y: {n: p for n, p in enumerate(PV.qrow(x, y)) if p}
        return s.sym((1, f(s.X[u], E[a]), f(s.X[u], E[b])), (-1, f(s.X[u], s.X[u]), f(E[a], E[b])))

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
        if k == 'D': raise Bad('a quotient row outside a box')
        if k == 's': out = s.y(r[1], r[1])
        elif k in ('P', 'C', 'N', 'F', 'V'): out = s.quad(r)
        elif k == 'M':
            if r[2][0] not in ('P', 'C', 'N', 'F'): raise Bad('bad product')
            out = s.cub(s.lin1(r[1]), s.get(r[2]))
        elif k == 'p':
            (f, x), (g, y) = s.linear(r[1]), s.linear(r[2]); out = {}
            if x != y: raise Bad('product of inequalities of different sides')
            for a, u in f.items():
                for b, v in g.items():
                    if s.side.get(a) != x or s.side.get(b) != x: raise Bad('a point of a disjoint line without the row that it is outside')
                    for n, z in s.y(a, b).items(): out[n] = PV.padd(out.get(n, {}), PV.pmul(PV.pmul(u, v), z))
        else:
            _, a, b, sg = r
            if a == b or a not in s.X or b not in s.X or not unit(sg): raise Bad('bad row')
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


def unit(v): return type(v) is int and v in (1, -1)


STRICT = frozenset('slcnoipPCNFMD')                                                                      # the kinds of rows that are > 0; the others (V, Q2, T2, C2, A2, …) count as only >= 0


def name(r):
    """a row name of the file (nested lists, a triple point as '025') as tuples"""
    T = lambda x: tuple(int(c) for c in x); k = r[0]
    if k in ('p', 'P', 'M'): return (k, name(r[1]), name(r[2]))
    if k == 'D':
        if len(r) != 5 or any(not m or len({tuple(e) for e, _ in m}) != len(m) or any(len(e) != 3 or any(type(v) is not int or v < 0 for v in e) or type(c) is not int or c <= 0 for e, c in m) for m in (r[2], r[4])): raise Bad('bad quotient row')
        return (k, name(r[1]), tuple((tuple(e), c) for e, c in r[2]), name(r[3]), tuple((tuple(e), c) for e, c in r[4]))
    if k in ('C', 'N'): return (k, T(r[1]), T(r[2]))
    if k == 'F': return (k, T(r[1]), T(r[2]), r[3], T(r[4]), r[5])
    if k == 'V': return (k, T(r[1]), T(r[2]), T(r[3]), r[4])
    if k in ('Q2', 'T2', 'A2'):
        P = (T(r[1]),) if k == 'Q2' else tuple(T(x) for x in r[1]) if k == 'T2' else T(r[1]); L = tuple((a, tuple(m), c) for a, m, c in r[2]); n = 4 if k == 'Q2' else len(P)
        if len(r) != 3 or not L or not P or any(type(a) is not int or not 0 <= a < n or len(m) != 4 or any(type(v) is not int or v < 0 for v in m) or type(c) is not int for a, m, c in L): raise Bad('bad row with squares')
        return (k, P, L)
    if k == 'C2':
        if len(r) != 4: raise Bad('bad row with squares')
        return (k, *name(['Q2', r[1], r[3]])[1:], name(r[2]))
    if k in ('d', 'r'): return (k, T(r[1]), T(r[2]), T(r[3]), T(r[4]))
    return (k, T(r[1])) if k in ('s', 't') else (k, T(r[1]), T(r[2]), r[3])


def boxname(r):
    """the name of a row on a box: a row with squares gets (kind, points, ((a, s, d, ((j, c), ...)), ...), w[, linear row])"""
    k = r[0]
    if k not in ('Q2', 'A2', 'C2'): return name(r)
    P, V, w = r[1], r[-2], r[-1]; P = tuple(int(c) for c in P); P = (P,) if k != 'A2' else P; I3 = lambda v: len(v) == 3 and all(type(z) is int for z in v); n = len(P) if k == 'A2' else 4
    if len(r) != 4 + (k == 'C2') or not P or len(w) != 3 or any(len(z) != 2 or any(type(y) is not int or y < 0 for y in z) for z in w) or not V or len({v[0] for v in V}) != len(V): raise Bad('bad row with squares')
    for a, s, d, L in V:
        if type(a) is not int or not 0 <= a < n or not I3(s) or not I3(d) or not L or any(not I3(j) or any(not 0 <= y <= z for y, z in zip(j, d)) or type(c) is not int for j, c in L): raise Bad('bad row with squares')
    return (k, P, tuple((a, tuple(s), tuple(d), tuple((tuple(j), c) for j, c in L)) for a, s, d, L in V), tuple(map(tuple, w)), *([name(r[2])] if k == 'C2' else []))


def flip(r):
    """the row of the mirror case: a triple point of plane 5 changes its sign  (Q2: U occurs twice; T2: t_X does not depend on the sign; the coordinates and h stay)"""
    if r[0] in ('l', 'c', 'n', 'o', 'i'): return (*r[:3], r[3] * (-1) ** ((5 in r[1]) + (5 in r[2])))
    if r[0] in ('P', 'M'): return (r[0], flip(r[1]), flip(r[2]))
    if r[0] == 'D': return (r[0], flip(r[1]), r[2], flip(r[3]), r[4])
    if r[0] == 'C2': return (*r[:-1], flip(r[-1]))
    if r[0] == 'A2' and len(r) == 4: return (*r[:2], tuple((a, s, d, tuple((j, -c) for j, c in L) if r[1][a] == 5 else L) for a, s, d, L in r[2]), r[3])
    if r[0] == 'A2': return (*r[:2], tuple((k, m, -c if r[1][k] == 5 else c) for k, m, c in r[2]))
    if r[0] == 'F': return (*r[:3], r[3] * (-1) ** (5 in r[2]), r[4], r[5] * (-1) ** (5 in r[4]))
    if r[0] == 'V': return (*r[:4], r[4] * (-1) ** ((5 in r[2]) + (5 in r[3])))
    return r


ONE = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))


def half(M, i, j, side, p=1, q=1):
    """the rays (columns of M) of one half: v_j -> p v_i + q v_j (side 0) or v_i -> p v_i + q v_j (side 1)"""
    a = j if side == 0 else i; return tuple(tuple(p * r[i] + q * r[j] if n == a else v for n, v in enumerate(r)) for r in M)


def leaves(D):
    """[(M, columns (row, monomial))] of the entry of a case: one identity or a tree; None when it is malformed"""
    out = []
    def walk(t, M, depth):
        if type(t) is not dict or depth > 200: return False
        if 'split' in t:
            i, j, *w = t['split']; p, q = w or (1, 1); ok = all(type(v) is int for v in (i, j, p, q)) and 0 <= i < j <= 3 and p > 0 and q > 0 and len(t['parts']) == 2
            return ok and all(walk(y, half(M, i, j, x, p, q), depth + 1) for x, y in enumerate(t['parts']))
        C = [(name(r), tuple(m)) for r, L in t['rows'] for m in L]; out.append((M, C))
        return bool(C) and len(set(C)) == len(C) and all(len(m) == 4 and all(type(v) is int and v >= 0 for v in m) for _, m in C) and any(r[0] in STRICT for r, _ in C)
    return out if walk(D.get('tree', D), ONE, 0) else None


class Pull:
    """the rows of a case with g = M h"""
    def __init__(s, R, M): s.R, s.P, s.F, s.B = R, {}, {}, {}; s.L = [{ONE[j]: M[i][j] for j in range(4) if M[i][j]} for i in range(4)]

    def mono(s, e):
        if e not in s.P:
            i = next((i for i in range(4) if e[i]), None); s.P[e] = C1 if i is None else PV.pmul(s.mono(tuple(v - (n == i) for n, v in enumerate(e))), s.L[i])
        return s.P[e]

    def pull(s, row):
        out = {}
        for k, p in row.items():
            q = {}
            for e, c in p.items():
                for a, v in s.mono(e).items(): q[a] = q.get(a, 0) + c * v
            out[k] = {a: v for a, v in q.items() if v}
        return {k: q for k, q in out.items() if q}

    def get(s, r):
        if r not in s.F: s.F[r] = s.squares(r) if r[0] in ('Q2', 'T2', 'A2') else s.R.cub(s.pull(s.R.lin1(r[3])), s.get(('Q2', *r[1:3]))) if r[0] == 'C2' else s.pull(s.R.get(r))
        return s.F[r]

    def squares(s, r):
        """a row Q2, T2 or A2: sum over i, j of v_i v_j (the row of the pair i, j with g = M h)"""
        k, P, L = r; v = {}; out = {}
        for a, m, c in L: v.setdefault(a, {}); v[a][m] = v[a].get(m, 0) + c
        if k == 'Q2' and s.R.side.get(P[0]) != -1: raise Bad('a square with a point that is not inside')
        if k == 'A2' and not (len(P) == 2 and P in s.R.cross or len(P) == 3 and s.R.side.get(P) == -1): raise Bad('planes without a known common point inside')
        for i in v:
            for j in v:
                b = (k, P[0], min(i, j), max(i, j)) if k == 'Q2' else (k, *sorted((P[i], P[j])))
                if b not in s.B: s.B[b] = s.pull({'Q2': s.R.bilinear, 'T2': s.R.y, 'A2': s.R.border}[k](*b[1:]))
                w = PV.pmul(v[i], v[j])
                for n, p in s.B[b].items(): out[n] = PV.padd(out.get(n, {}), PV.pmul(w, p))
        return {n: q for n, q in ((n, {e: c for e, c in p.items() if c}) for n, p in out.items()) if q}


def trees(a=0, b=4):
    """the binary trees with the inner nodes a .. b - 1 in this order: (root, left, right)"""
    return [None] if a >= b else [(r, x, y) for r in range(a, b) for x in trees(a, r) for y in trees(r + 1, b)]


def paths(t):
    """for each of the four gaps the edges on its path from the root; the edges are numbered from the root, left before right"""
    P = {}; n = itertools.count()
    def walk(t, up):
        P[t[0]] = up
        for c in t[1:]:
            if c: walk(c, up + (next(n),))
    walk(t, ()); return [P[i] for i in range(4)]


def boxes(L):
    """[(paths, box, D, columns (row, j))] of the 14 trees of boxes, or None"""
    out = []; Tr = trees()
    def walk(t, P, B, depth):
        if type(t) is not dict or depth > 200: return False
        if 'split' in t:
            e, p, q = t['split'] if type(t['split']) is list and len(t['split']) == 3 else (t['split'], 1, 2)
            if any(type(v) is not int for v in (e, p, q)) or not 0 <= e <= 2 or not 0 < p < q or len(t['parts']) != 2: return False
            l, h = B[e]; m = l + (h - l) * Fraction(p, q); return all(walk(y, P, B[:e] + (x,) + B[e + 1:], depth + 1) for x, y in zip(((l, m), (m, h)), t['parts']))
        C = [(boxname(r), tuple(m)) for r, L in t['rows'] for m in L]; D = tuple(t['deg']); out.append((P, B, D, C))
        return bool(C) and len(set(C)) == len(C) and len(D) == 3 and all(len(m) == 3 and all(type(v) is int and v >= 0 for v in m) for m in [D] + [m for _, m in C]) and any(r[0] in STRICT for r, _ in C)
    return out if len(L) == len(Tr) == 14 and all(walk(t, paths(Tr[n]), ((Fraction(0), Fraction(1)),) * 3, 0) for n, t in enumerate(L)) else None


class Box:
    """the rows of a case on a box, g_i = the product of the x_e on the path P[i]"""
    def __init__(s, R, P, B, D): s.R, s.P, s.D, s.F, s.B, s.W = R, P, D, {}, {}, {}; s.b = [(lcm(l.denominator, h.denominator), l, h) for l, h in B]

    def pull(s, row):
        out = {}
        for k, p in row.items():
            q = {}
            for a, c in p.items(): e = [0, 0, 0]; [e.__setitem__(i, e[i] + v) for v, P in zip(a, s.P) for i in P]; e = tuple(e); q[e] = q.get(e, 0) + c
            q = {a: v for a, v in q.items() if v}
            if q: out[k] = q
        return out

    def weight(s, a, b):
        """prod_e (q - d x_e)^a_e (d x_e - p)^b_e for the box p / d < x_e < q / d:  a polynomial that is > 0 in the box"""
        if (a, b) not in s.W:
            f = {(0, 0, 0): 1}
            for e, (d, l, h) in enumerate(s.b):
                for c0, c1, n in ((int(h * d), -d, a[e]), (-int(l * d), d, b[e])):
                    for _ in range(n):
                        g = {}
                        for x, c in f.items():
                            for y, z in ((x, c0), (x[:e] + (x[e] + 1,) + x[e + 1:], c1)):
                                if z: g[y] = g.get(y, 0) + c * z
                        f = {x: c for x, c in g.items() if c}
            s.W[a, b] = f
        return s.W[a, b]

    def row(s, r):
        """(the row r in x without common powers of the x_e and without a common integer factor, its degrees)"""
        if r not in s.F:
            k = r[0]; F = {}
            if k in ('s', 'l'): F = s.pull({('Q', n): p for n, p in s.R.lin1(r).items()})
            elif k == 'P':
                f, g = s.row(r[1])[0], s.row(r[2])[0]
                if any(n[0] != 'Q' for n in (*f, *g)): raise Bad('no linear row')
                for (_, m), u in f.items():
                    for (_, n), v in g.items(): add(F, ('QQ', min(m, n), max(m, n)), mul3(u, v))
            elif k == 'M':
                if r[2][0] not in ('P', 'C', 'N', 'F'): raise Bad('bad product')
                f = s.row(r[1])[0]
                if any(n[0] != 'Q' for n in f): raise Bad('no linear row')
                F = s.R.cub({n: p for (_, n), p in f.items()}, s.row(r[2])[0], mul3)
            elif k == 'D':
                for q, m in (r[1:3], r[3:5]):
                    if q[0] not in ('s', 'l', 'P', 'C', 'N', 'F', 'D'): raise Bad('bad quotient row')
                    for n, p in s.row(q)[0].items(): add(F, n, mul3(p, dict(m)))
            else: F = s.pull(s.R.get(r))
            F = {n: q for n, p in F.items() for q in [{e: c for e, c in p.items() if c}] if q}
            if not F: raise Bad('an empty row')
            lo = [min(e[i] for p in F.values() for e in p) for i in range(3)]; d = gcd(*(c for p in F.values() for c in p.values())); s.F[r] = {n: {tuple(v - w for v, w in zip(e, lo)): c // d for e, c in p.items()} for n, p in F.items()}, tuple(max(e[i] for p in F.values() for e in p) - lo[i] for i in range(3))
        return s.F[r]

    def column(s, r, j):
        """the row r times its multiplier"""
        if r[0] in ('Q2', 'A2', 'C2'):
            if any(j): raise Bad('a multiplier of a row with squares')
            return s.squares(r)
        F, n = s.row(r); a = tuple(D - m - b for D, m, b in zip(s.D, n, j))
        if min(a) < 0: raise Bad('a multiplier of too high degree')
        w = s.weight(a, j); return {k: mul3(p, w) for k, p in F.items()}

    def squares(s, r):
        """a row Q2, C2 or A2 with its multiplier (see above)"""
        k, P, V, w = r[:4]; v = {}; out = {}; b = 'A2' if k == 'A2' else 'Q2'
        for a, sh, d, L in V:
            f = {}
            for j, c in L:
                for x, z in s.weight(tuple(y - i for y, i in zip(d, j)), j).items(): f[x] = f.get(x, 0) + c * z
            v[a] = {tuple(y - i for y, i in zip(x, sh)): c for x, c in f.items() if c}
        if b == 'Q2' and s.R.side.get(P[0]) != -1: raise Bad('a square with a point that is not inside')
        if b == 'A2' and not (len(P) == 2 and P in s.R.cross or len(P) == 3 and s.R.side.get(P) == -1): raise Bad('planes without a known common point inside')
        for i in v:
            for j in v:
                q = (b, P[0], min(i, j), max(i, j)) if b == 'Q2' else (b, *sorted((P[i], P[j])))
                if q not in s.B: s.B[q] = s.pull({'Q2': s.R.bilinear, 'A2': s.R.border}[b](*q[1:]))
                u = mul3(v[i], v[j])
                for n, p in s.B[q].items():
                    o = out.setdefault(n, {})
                    for e, c in mul3(u, p).items(): o[e] = o.get(e, 0) + c
        if k == 'C2':
            f = s.row(r[4])[0]
            if any(n[0] != 'Q' for n in f): raise Bad('no linear row')
            out = s.R.cub({n: p for (_, n), p in f.items()}, out, mul3)
        m = s.weight(tuple(z[0] for z in w), tuple(z[1] for z in w)); return {n: mul3(p, m) for n, p in out.items()}


def add(F, n, p):
    """F[n] += p"""
    o = F.setdefault(n, {})
    for e, c in p.items(): o[e] = o.get(e, 0) + c


def mul3(f, g):
    """the product of two polynomials {(a, b, c): coefficient}"""
    out = {}
    for (a, b, c), u in f.items():
        for (x, y, z), v in g.items(): k = (a + x, b + y, c + z); out[k] = out.get(k, 0) + u * v
    return {k: v for k, v in out.items() if v}


def boxsystem(R, C):
    """as system() for a box: the unknowns times the monomials in x"""
    E = {}
    for n, (r, j) in enumerate(C):
        for k, p in R.column(r, j).items():
            for e, c in p.items(): E.setdefault((k, e), []).append((n, c))
    return E


def system(R, C):
    """{(unknown, monomial): [(number of the column, integer)]} of the columns (row, monomial)"""
    E = {}
    for n, (r, m) in enumerate(C):
        for k, p in R.get(r).items():
            for e, c in p.items(): E.setdefault((k, e[0] + m[0], e[1] + m[1], e[2] + m[2], e[3] + m[3]), []).append((n, c))
    return E


def holds(E, m): return min(m) > 0 and all(sum(c * m[n] for n, c in L) == 0 for L in E.values())


def multipliers(E, n):
    """the positive solution of the system (unique up to a factor), or None; its properties are tested by holds(), so how it is found (kernel.py or flint) does not matter"""
    L = list(E.values())
    if n > 300 and kernel:
        a, b, c = zip(*[(j, a, c) for j, l in enumerate(L) for a, c in l]); A = {}
        for j, i, v in zip(a, b, c): A[j, i] = A.get((j, i), 0) + v
        A = {k: v for k, v in A.items() if v}; m, why = kernel.solve(kernel.sp.csr_matrix((range(1, len(A) + 1), tuple(zip(*A))), shape=(len(L), n), dtype='int64'), values=list(A.values()))
        if m: return m
        if why not in ('lifting', 'digits'): return None
    q = 2 ** 61 - 1; A = flint.nmod_mat(n, len(L), q); D = [[0] * n for _ in L]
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
        try: L = boxes(d['boxes']) if 'boxes' in d else leaves(d)
        except Bad as e: return str(e), None
        o, t, b, _, rows = cs[n]
        if L is None: return 'bad certificate', None
        mi = index.get((tuple(o)[::-1], tuple(t)[:5] + (-t[5],), tuple(b))); m = [None] * len(L)
        for k in (n, mi):                                                                                              # the mirror case: g in reversed order, so the rows of M in reversed order, the same monomials in h
            if k is None or k in good: continue
            if not PV.frame_agrees(cs[k][0]): return 'frame convention mismatch', None
            R = Rows(cs[k][0], cs[k][4], cross); err = None
            for x, (M, *B, C) in enumerate(L):                                                                         # M: the matrix of a cone or the paths of the gaps in a tree, B: box and degree
                try: E = (boxsystem(Box(R, M if k == n else M[::-1], *B), C if k == n else [(flip(r), a) for r, a in C]) if B else system(Pull(R, M if k == n else M[::-1]), C if k == n else [(flip(r), a) for r, a in C]))
                except Bad as e: err = str(e); break
                if m[x] is None: m[x] = multipliers(E, len(C))
                if m[x] is None or not holds(E, m[x]): err = 'the identity has no positive solution'; break
            if err is None: good[k] = max(len(str(v)) for y in m for v in y)
            elif k == n: return f'case {n}: {err}', None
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
