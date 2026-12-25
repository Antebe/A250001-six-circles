"""prodverify: independent exact check of product-relaxation certificates (work_qlp/certs_prod/<id>.json.gz, written by prodcert.py).

Setting.  The circles of the arrangement are relabelled by the stored permutation (old circle c becomes perm[c]); planes 0..3 of the relabelled
arrangement are the coordinate planes, plane 4 is (1,1,1,1), plane 5 is H5 = G5(order) g with g > 0 (the chamber of the case).  A realization is a
quadric Q (10 coefficients q) for which, in one of the enumerated cases (order, tau, bits),
    s Q(X_a, X_b) > 0                           for every row without lens parameter (X_t = cofactor vector of three planes: a triple point),
    D(P, R) = Q(P,R)^2 - Q(P,P) Q(R,R) > 0      for distinct triple points P, R on the line of a crossing pair, or both inside the sphere,
    N(P, R) = Q(P,P) Q(R,R) - Q(P,R)^2 > 0      for distinct triple points P, R on the line of a non-crossing pair,
    R(X, Z) = Q(X,Z)^2 - Q(X,X) Q(Z,Z) >= 0     for a triple point X inside the sphere and ANY integer vector Z (signature term, see Terms).
A certificate for the cone g = M u, u > 0, is a list of (term, mu, c), c > 0 rational, term in {L_a L_b, D, N}, with
    sum c u^mu term(q; M u) = 0     identically in (q, u):   no realization has its sixth plane in the open cone.
Checked here, from the arrangement alone:  (1) the cases listed in the file are exactly the cases enumerated for the relabelled arrangement
(chi.cases, the same enumeration as qverify.py);  (2) every term of every certificate is one of the valid constraints above, re-derived here from the
rows of the case;  (3) the identity, by expanding it as a polynomial in u with integer coefficients (no sampling);  (4) the cones of a case cover the
chamber (leaves of an edge-bisection tree rooted at the identity; each split is checked to be a subdivision).
Several gauges.  A case has a gauge-independent key (case_key: the chirotope of the six oriented planes, up to a global sign); a realization has one
key and lies, in every gauge, in a case with that key.  A file may therefore refute different keys in different gauges ('parts'): accepted when every
key of the first gauge is, in some gauge of the file, either absent from the enumeration or has all its cases certified.
Toric charts.  A case may be certified, instead of by cones, by boxes in the charts of the chamber given by rooted trees on the gaps ('trees', see
boxes_refute): Bernstein multipliers y^beta (1 - y)^(k - beta) on every box of a tiling of the unit cube of every chart.  Inside a box, a tree (tree_refute)
may cut it, split it by the sign of a divisor h(g) ('hsplit', divisor terms ['H', ..]), refute a region by a polynomial chart ('pchart': boxes in
coordinates w with gaps G(w), G(phi(x)) = m(x) g(x), m > 0), or reflect a coordinate (['flip': x_b = 1 - y_b], so that the edge {x_a = 0, x_b = 1} can be
split like a corner; see the comment blocks at the end of the file for both).
Cubic box certificates.  The terms of a box certificate may all be cubic: ['C', row, term] = a linear row of the case times a term of the list above
(Terms).  At a realization in the open box the row and the term are positive (R, S: non-negative), so the same argument applies to the identity
    sum c y^beta (1 - y)^(k - beta) row(q) term(q; g(x(y))) = 0   identically in (q, y),   now a polynomial of degree three in q.
Files.  CERTDIR/<id>.json.gz, or, for a file above the size limit of the repository, its pieces CERTDIR/<id>.json.gz.part00, .part01, .. (splitbig.sh):
the file is the concatenation of the pieces.  Numbers used more than once may be stored in a list 'nums' of the file: the coefficient '#j' stands for its
entry j (numpack.py; the identities are checked on the numbers themselves).
Prints "6 <id> prod" for every verified id (stdout), diagnostics on stderr.      usage: prodverify.py < ids      env CERTDIR"""
import sys, os, json, gzip, itertools, glob, gc
if not __debug__: raise SystemExit('prodverify: python -O removes the assertions, run without it')
from fractions import Fraction
from math import lcm, comb
import hyp_lp
sys.set_int_max_str_digits(0)                         # coefficients may have more than 4300 digits (Python's default limit for int(str))
try: import numpy as np                   # only for the fast expansion in box_identity; PVPY=1 uses the plain one
except ImportError: np = None
sys.path.insert(0, 'work_qlp'); import qlp, pcert, subdiv, chi
CERTDIR = os.environ.get('CERTDIR', 'work_qlp/certs_prod')
NUMS = []                                                               # the list 'nums' of the file under verification


def num(c):
    """a coefficient of a certificate: an integer or fraction (string), or '#j' = entry j of the list 'nums' of the file"""
    return Fraction(NUMS[int(c[1:])] if type(c) is str and c[:1] == '#' else c)


PAIRS = [(a, b) for a in range(4) for b in range(a, 4)]                 # the 10 coefficients q_ab of Q(x, y) = sum q_ab (x_a y_b + x_b y_a) [a < b] + sum q_aa x_a y_a
QQ = [(i, j) for i in range(10) for j in range(i, 10)]                  # the 55 monomials q_i q_j
CC = [(i, j, k) for i in range(10) for j in range(i, 10) for k in range(j, 10)]      # the 220 monomials q_i q_j q_k (cubic terms)
CI = {m: n for n, m in enumerate(CC)}


# ---- polynomials in u_0..u_3 with integer coefficients: {exponent tuple: int}
def padd(p, q, f=1):
    r = dict(p)
    for k, v in q.items():
        t = r.get(k, 0) + f * v
        if t: r[k] = t
        else: r.pop(k, None)
    return r


def pmul(p, q):
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(a + b for a, b in zip(k1, k2)); t = r.get(k, 0) + v1 * v2
            if t: r[k] = t
            else: r.pop(k, None)
    return r


def det3(m):
    t = lambda a, b, c: pmul(pmul(m[0][a], m[1][b]), m[2][c])
    r = {}
    for (a, b, c), s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((1, 0, 2), -1), ((2, 1, 0), -1)): r = padd(r, t(a, b, c), s)
    return r


def cofactor(rows):
    """the point common to three planes (rows of polynomials): x_l = (-1)^l det(rows without column l)"""
    return [{k: v * (-1) ** l for k, v in det3([[r[c] for c in range(4) if c != l] for r in rows]).items()} for l in range(4)]


def qrow(x, y):
    """the 10 coefficient polynomials of q -> Q(x, y)"""
    return [pmul(x[a], y[a]) if a == b else padd(pmul(x[a], y[b]), pmul(x[b], y[a])) for a, b in PAIRS]


def form(A, B):
    """the 55 coefficient polynomials of the quadratic form (A.q)(B.q)"""
    return [pmul(A[i], B[i]) if i == j else padd(pmul(A[i], B[j]), pmul(A[j], B[i])) for i, j in QQ]


def form3(A, F):
    """the 220 coefficient polynomials of the cubic form (A.q) F(q): A the 10 coefficients of a linear form, F the 55 coefficients of a quadratic form"""
    out = [{} for _ in CC]
    for a in range(10):
        if not A[a]: continue
        for n, (i, j) in enumerate(QQ):
            if F[n]: m = CI[tuple(sorted((a, i, j)))]; out[m] = padd(out[m], pmul(A[a], F[n]))
    return out


def planes(order, M):
    """the six planes as polynomials in u for the cone g = M u of the chamber 'order' (positions of the symbols 0, a, b, c, d in increasing order)"""
    one = {(0, 0, 0, 0): 1}; H = [[one if c == r else {} for c in range(4)] for r in range(4)] + [[one] * 4]
    g = [{tuple(int(k == j) for k in range(4)): M[t][j] for j in range(4) if M[t][j]} for t in range(4)]        # gap t as a linear form in u
    pos = {sym: t for t, sym in enumerate(order)}; row = []
    for sym in range(1, 5):                                             # coordinate sym-1 of H5 = (value of the symbol) - (value of symbol 0) = signed sum of the gaps between them
        lo, hi = sorted((pos[0], pos[sym])); p = {}
        for t in range(lo, hi): p = padd(p, g[t], 1 if pos[sym] > pos[0] else -1)
        row.append(p)
    return H + [row]


def frame_agrees(order):
    """the triple points used here are those of pcert.Frame (to which the rows of a case refer): compared exactly at an integer point"""
    Fr = pcert.Frame(6, order, 0); g = [3, 5, 7, 11]; H = planes(order, [[int(r == c) for c in range(4)] for r in range(4)])
    ev = lambda p: sum(v * g[0] ** k[0] * g[1] ** k[1] * g[2] ** k[2] * g[3] ** k[3] for k, v in p.items())
    for tri in itertools.combinations(range(6), 3):
        if [ev(p) for p in cofactor([H[t] for t in tri])] != [int(pcert.peval(p, g)) for p in Fr.X[tri]]: return False
    return True


def split_checked(M):
    """the two children of subdiv.split, after checking that they subdivide the cone of M: one generator of M replaced by a positive combination
    of it and another generator, once on each side"""
    cols = lambda X: [tuple(X[i][j] for i in range(4)) for j in range(4)]
    P = cols(M); ch = subdiv.split(M); assert len(ch) == 2; C1, C2 = cols(ch[0]), cols(ch[1])
    d1 = [j for j in range(4) if C1[j] != P[j]]; d2 = [j for j in range(4) if C2[j] != P[j]]
    assert len(d1) == 1 and len(d2) == 1 and d1 != d2 and C1[d1[0]] == C2[d2[0]]
    a, b = d1[0], d2[0]; mid = C1[a]; ok = False
    for al in range(1, 200):                                            # mid = (al * P[a] + be * P[b]) / k with al, be, k > 0
        for be in range(1, 200):
            v = [al * x + be * y for x, y in zip(P[a], P[b])]
            if all(x * mid[0] == y * v[0] for x, y in zip(v, mid)) and any(mid) and all(x >= 0 for x in mid) and (mid[0] != 0 or v[0] == 0) and all((x == 0) == (y == 0) for x, y in zip(v, mid)): ok = True; break
        if ok: break
    assert ok and all(x * w == y * z for x, y in zip(v, mid) for z, w in zip(v, mid)), 'split is not a subdivision'
    return ch


def covered(M, have, depth=0):
    if tuple(map(tuple, M)) in have: return True
    if depth > 40: return False
    return all(covered(c, have, depth + 1) for c in split_checked(M))


def det4(rows):
    r = {}
    for c in range(4):
        if rows[0][c]: r = padd(r, pmul(rows[0][c], det3([[x[k] for k in range(4) if k != c] for x in rows[1:]])), (-1) ** c)
    return r


def case_key(order, tau, p):
    """gauge-independent key of a case: signs of the 15 minors of the ORIENTED planes tau_c H_c, rows in the order of the original circle labels
    (original circle x is plane p[x]), up to a global sign.  Each minor is a polynomial in the gaps whose coefficients have one sign, so its sign is
    constant on the open chamber (checked).  A realization has one key; in every gauge it lies in a case with that key."""
    H = planes(order, [[int(r == c) for c in range(4)] for r in range(4)]); out = []
    for S in itertools.combinations(range(6), 4):
        d = det4([H[p[x]] for x in S]); sg = {v > 0 for v in d.values()}; assert len(sg) == 1, 'minor without constant sign'
        s = 1 if sg.pop() else -1
        for x in S: s *= tau[p[x]]
        out.append(s)
    return tuple(x * out[0] for x in out)


def valid_rows(rows):
    """the valid linear rows s Q(X_a, X_b) > 0 of a case (rows without lens parameter) and the triple points inside the sphere"""
    lin = set(); inside = set()
    for sg, va, vb in rows:
        if len(va) == 1 and len(vb) == 1 and va[0][0] == -1 and vb[0][0] == -1 and sg in (1, -1) and va[0][2] in (1, -1) and vb[0][2] in (1, -1):
            a, b = sorted((tuple(va[0][1]), tuple(vb[0][1]))); s = sg * va[0][2] * vb[0][2]; lin.add((s, a, b))
            if a == b and s == -1: inside.add(a)
    return lin, inside


def arc_rows(rows):
    """the rows  -Q(c_P P + lambda c_R R, c_X X) > 0  of a case, lambda > 0 a lens parameter: P' = c_P P and R' = c_R R are the end rays of the arc of the
    line of a crossing pair that holds both vertices, {P' + lambda R'} between the two (positive) roots is the chord between the vertices, and the row says
    that the chord lies in the nappe of the inside vector X' = c_X X.  Kept only when the case also has the row  -Q(y, y) > 0  of the chord point
    y = P' + lambda R'.  returns {(X, c_X, P, c_P, R, c_R)}"""
    out = set(); have = {(sg, va, vb) for sg, va, vb in rows if va == vb and len(va) == 2}
    for sg, va, vb in rows:
        if sg != -1 or len(va) + len(vb) != 3: continue
        one, two = (va, vb) if len(va) == 1 else (vb, va)
        if len(one) != 1 or len(two) != 2 or one[0][0] != -1 or two[0][0] != -1 or type(two[1][0]) is not int or two[1][0] < 0: continue
        if any(t[2] not in (1, -1) for t in (one[0], two[0], two[1])) or (-1, two, two) not in have: continue
        out.add((tuple(one[0][1]), int(one[0][2]), tuple(two[0][1]), int(two[0][2]), tuple(two[1][1]), int(two[1][2])))
    return out


class Terms:
    """the constraints of a case on the cone g = M u as quadratic forms in q: 55 coefficient polynomials in u.  get(term) checks that the term is one of
    the valid constraints (a product of two linear rows of the case, D of a crossing pair or of two inside points, N of a non-crossing pair, or a
    nappe term A).   Nappe terms  ['A', w, [X, c_X], [P, c_P], [R, c_R]]:  (X, c_X, P, c_P, R, c_R) is an arc row of the case (arc_rows), X is inside and
    P, R are outside (rows of the case).  With P' = c_P P, R' = c_R R, X' = c_X X the form Q(P' + lambda R', P' + lambda R') has two positive roots (the
    vertices), the points with lambda between them are timelike and form a connected set, so they lie in one nappe, the nappe of X' (the arc row).  The
    mean of the roots is -Q(P',R') / Q(R',R') and the mean of the inverse roots is -Q(P',R') / Q(P',P'), hence (Q(R',R') > 0, Q(P',P') > 0)
        A_1 = -Q(X', Q(R',R') P' - Q(P',R') R') > 0,     A_2 = -Q(X', Q(P',P') R' - Q(P',R') P') > 0        (two timelike vectors of one nappe: Q < 0)
    Signature terms  ['R', X, [z_0, z_1, z_2, z_3]]:  X is inside (the case has the row -Q(X, X) > 0) and Z is any nonzero integer vector.  Q is the form
    of a sphere, of signature (3, 1), and X is timelike, so Q is positive definite on the Q-orthogonal complement of X.  With Z = a X + Z', Q(X, Z') = 0:
        R = Q(X,Z)^2 - Q(X,X) Q(Z,Z) = -Q(X,X) Q(Z',Z') >= 0,       zero exactly when Z is parallel to X
    (the reversed Cauchy-Schwarz inequality; D of two inside points is the case Z = another inside point).  R is only non-negative, so an identity
    must contain at least one term of the other kinds (strictly positive at a realization): checked in box_identity and for the cones.
    Square terms  ['S', [z_0, .., z_9]]:  z a nonzero integer vector, the form (z . q)^2 of the coefficient vector q of the quadric: a real square, >= 0 for every
    quadric (no geometry used); like R it is only non-negative.
    Cubic terms  ['C', row, term]:  row = [s, a, b] is a linear row of the case (s Q(X_a, X_b) > 0 at a realization) and term is a valid term of one of the kinds
    above; the cubic form  row(q) * term(q),  220 coefficient polynomials (monomials q_i q_j q_k, CC).  Positive at a realization when the term is (L, D, N, A),
    non-negative for R and S.  An identity has terms of one degree only (box_identity); cubic terms are not accepted in cone certificates."""
    def __init__(s, order, M, lin, inside, cross, non, arcs=()): s.H = planes(order, M); s.X = {}; s.L = {}; s.F = {}; s.lin, s.inside, s.cross, s.non = lin, inside, cross, non; s.arcs = set(arcs)
    def pt(s, tri):
        if tri not in s.X: s.X[tri] = cofactor([s.H[t] for t in tri])
        return s.X[tri]
    def lrow(s, r):
        if r not in s.L: s.L[r] = [{k: r[0] * v for k, v in pp.items()} for pp in qrow(s.pt(r[1]), s.pt(r[2]))]
        return s.L[r]
    def get(s, term):
        """(error, None) or (None, the 55 polynomials)"""
        key = json.dumps(term)
        if key not in s.F:
            if term[0] == 'L':
                r1 = (term[1][0], tuple(term[1][1]), tuple(term[1][2])); r2 = (term[2][0], tuple(term[2][1]), tuple(term[2][2]))
                if r1 not in s.lin or r2 not in s.lin: return 'term is not a product of two rows of the case', None
                s.F[key] = form(s.lrow(r1), s.lrow(r2))
            elif term[0] in ('D', 'N'):
                P, R = tuple(term[1]), tuple(term[2]); sh = tuple(sorted(set(P) & set(R)))
                if P == R or any(len(t) != 3 or list(t) != sorted(set(t)) or not all(0 <= x < 6 for x in t) for t in (P, R)): return 'bad point pair', None
                if term[0] == 'D' and not ((len(sh) == 2 and sh in s.cross) or (P in s.inside and R in s.inside)): return 'D term is not valid', None
                if term[0] == 'N' and not (len(sh) == 2 and sh in s.non): return 'N term is not valid', None
                pr = qrow(s.pt(P), s.pt(R)); d = [padd(x, y, -1) for x, y in zip(form(pr, pr), form(qrow(s.pt(P), s.pt(P)), qrow(s.pt(R), s.pt(R))))]
                s.F[key] = d if term[0] == 'D' else [{k: -v for k, v in x.items()} for x in d]
            elif term[0] == 'A':
                try: w = term[1]; (x, cx), (p, cp), (r, cr) = [(tuple(v[0]), v[1]) for v in term[2:5]]
                except (TypeError, ValueError, IndexError): return 'bad nappe term', None
                if len(term) != 5 or w not in (1, 2) or any(type(c) is not int for c in (cx, cp, cr)): return 'bad nappe term', None
                if (x, cx, p, cp, r, cr) not in s.arcs or x not in s.inside or (1, p, p) not in s.lin or (1, r, r) not in s.lin: return 'A term is not valid', None
                pr = qrow(s.pt(p), s.pt(r)); xp = qrow(s.pt(x), s.pt(p)); xr = qrow(s.pt(x), s.pt(r))
                if w == 1: d = [padd(a, b, -1) for a, b in zip(form(pr, xr), form(qrow(s.pt(r), s.pt(r)), xp))]; sg = cx * cp
                else: d = [padd(a, b, -1) for a, b in zip(form(pr, xp), form(qrow(s.pt(p), s.pt(p)), xr))]; sg = cx * cr
                s.F[key] = [{k: sg * v for k, v in y.items()} for y in d]
            elif term[0] == 'R':
                try: P = tuple(term[1]); Z = list(term[2])
                except (TypeError, IndexError): return 'bad signature term', None
                if len(term) != 3 or P not in s.inside or len(Z) != 4 or any(type(z) is not int for z in Z) or not any(Z): return 'R term is not valid', None
                Zp = [{(0, 0, 0, 0): z} if z else {} for z in Z]; pr = qrow(s.pt(P), Zp)
                s.F[key] = [padd(x, y, -1) for x, y in zip(form(pr, pr), form(qrow(s.pt(P), s.pt(P)), qrow(Zp, Zp)))]
            elif term[0] == 'S':
                try: Z = list(term[1])
                except (TypeError, IndexError): return 'bad square term', None
                if len(term) != 2 or len(Z) != 10 or any(type(z) is not int for z in Z) or not any(Z): return 'S term is not valid', None
                Zr = [{(0, 0, 0, 0): z} if z else {} for z in Z]; s.F[key] = form(Zr, Zr)
            elif term[0] == 'C':
                try: r = (term[1][0], tuple(term[1][1]), tuple(term[1][2])); t2 = term[2]
                except (TypeError, IndexError): return 'bad cubic term', None
                if len(term) != 3 or r not in s.lin or type(t2) is not list or not t2 or t2[0] not in ('L', 'D', 'N', 'A', 'R', 'S'): return 'C term is not valid', None
                err, F2 = s.get(t2)
                if err: return err, None
                s.F[key] = form3(s.lrow(r), F2)
            elif term[0] == 'H':                                        # divisor term (sigma h)^p * term: valid only inside a divisor split of a tree (box_identity, hs)
                try: h = {tuple(int(v) for v in e): int(c) for e, c in term[1]}; sg, p, t2 = term[2], term[3], term[4]
                except (TypeError, ValueError, IndexError): return 'bad divisor term', None
                h = {e: c for e, c in h.items() if c}
                if len(term) != 5 or sg not in (1, -1) or type(p) is not int or not 1 <= p <= 8 or type(t2) is not list or not t2 or t2[0] not in ('L', 'D', 'N', 'A', 'R', 'S'): return 'H term is not valid', None
                if not h or any(len(e) != 4 or min(e) < 0 for e in h) or len({sum(e) for e in h}) != 1: return 'H term is not valid', None
                err, F2 = s.get(t2)
                if err: return err, None
                f = {e: sg * c for e, c in h.items()}; m = {(0, 0, 0, 0): 1}
                for _ in range(p): m = pmul(m, f)
                s.F[key] = [pmul(m, x) for x in F2]
            else: return 'unknown term', None
        return None, s.F[key]


# ---- toric charts of the chamber.  The constraints are homogeneous in g (checked), and g and t g (t > 0) give the same sixth plane, so g_root = 1 may be
# assumed.  A chart is a rooted tree on the gaps 0..3 (par[a] = parent of gap a, -1 for the root); on the part of the chamber where every gap is smaller
# than its parent,  x_a = g_a / g_par(a) in (0, 1)  for the three non-root gaps and  g_a = product of x_b over the gaps b on the path from a up to the root
# (root excluded).  Every g with four distinct gaps lies in the part of some chart of the file (checked for the 24 orders of the gaps); the set of sixth
# planes of realizations is open, so it is enough to exclude the open boxes of a tiling of the cube [0, 1]^3 of every chart.
# A box lo <= x <= hi, x = lo + (hi - lo) y, is excluded by a list of (term, beta, k, c), c > 0, 0 <= beta <= k, with
#     sum c y^beta (1 - y)^(k - beta) term(q; g(x(y))) = 0   identically in (q, y)        (the multipliers are positive for y in (0, 1)^3).
def chart(par):
    """(None, None) for an invalid tree, else (non-root gaps in increasing order, for every gap the 0/1 exponents of the x of these gaps)"""
    if type(par) is not list or len(par) != 4 or any(type(x) is not int for x in par) or sorted(par)[0] != -1 or sorted(par)[1] < 0 or max(par) > 3: return None, None
    root = par.index(-1); nodes = [a for a in range(4) if a != root]; E = []
    for a in range(4):
        path = []; b = a
        while b != root:
            if b in path: return None, None                                 # a cycle
            path.append(b); b = par[b]
        E.append([int(x in path) for x in nodes])
    return nodes, E


def charts_cover(pars):
    """every strict order of the four gaps has, in some tree, every gap below its parent"""
    for perm in itertools.permutations(range(4)):
        rank = {a: r for r, a in enumerate(perm)}
        if not any(all(rank[a] < rank[par[a]] for a in range(4) if par[a] != -1) for par in pars): return False
    return True


def tiles(boxes):
    """boxes inside the unit cube, no two with a common interior point, total volume 1: the closed boxes cover the cube"""
    vol = 0
    for n, (lo, hi) in enumerate(boxes):
        if len(lo) != 3 or len(hi) != 3 or not all(0 <= l < h <= 1 for l, h in zip(lo, hi)): return False
        vol += (hi[0] - lo[0]) * (hi[1] - lo[1]) * (hi[2] - lo[2])
        for lo2, hi2 in boxes[:n]:
            if all(max(l, l2) < min(h, h2) for l, h, l2, h2 in zip(lo, hi, lo2, hi2)): return False
    return vol == 1


def upoly(a, b, e):
    """coefficients of (a + b y)^e, a list of integers"""
    r = [1]
    for _ in range(e): r = [(r[i] * a if i < len(r) else 0) + (r[i - 1] * b if i else 0) for i in range(len(r) + 1)]
    return r


def cmul(A, u, axis):
    """the dense polynomial A (nested lists [q][i][j][k] of integers) times the univariate polynomial u in the variable of the given axis (0, 1, 2)"""
    n = [len(A[0]), len(A[0][0]), len(A[0][0][0])]; m = list(n); m[axis] += len(u) - 1
    R = [[[[0] * m[2] for _ in range(m[1])] for _ in range(m[0])] for _ in A]
    for q, Aq in enumerate(A):
        Rq = R[q]
        for i in range(n[0]):
            for j in range(n[1]):
                row = Aq[i][j]
                for k in range(n[2]):
                    v = row[k]
                    if v:
                        for d, c in enumerate(u):
                            if c:
                                if axis == 0: Rq[i + d][j][k] += c * v
                                elif axis == 1: Rq[i][j + d][k] += c * v
                                else: Rq[i][j][k + d] += c * v
    return R


def _box_terms_mono(TM, E, lo, hi, terms):
    """the given terms on the box as dense polynomials in y, x = lo + (hi - lo) y, all multiplied by the same positive integer;
    before that every term is divided by the largest monomial of x that divides all its coefficients (a positive number at every point of the open cube).
    returns (error, None, None) or (None, the degree bound of the x-polynomials on each axis, {term as json: nested lists [q][i][j][k]});  q runs over the 55
    monomials of degree two, or, when the terms are cubic, over the 220 monomials of degree three (all terms of one call have the same degree)"""
    den = [lcm(l.denominator, h.denominator) for l, h in zip(lo, hi)]; a = [int(l * d) for l, d in zip(lo, den)]; b = [int((h - l) * d) for l, h, d in zip(lo, hi, den)]
    XP = {}; deg = [0, 0, 0]                                             # terms as polynomials in x: 55 dicts {exponents of x: integer}
    for term in terms:
        err, F = TM.get(term)
        if err: return err, None, None
        if len({sum(k) for poly in F for k in poly}) > 1: return 'term is not homogeneous in the gaps', None, None
        if len(F) != len(TM.get(terms[0])[1]): return 'terms of different degree in the quadric', None, None
        XP[json.dumps(term)] = P = []
        for poly in F:
            px = {}
            for k, v in poly.items():
                ex = tuple(sum(k[g] * E[g][j] for g in range(4)) for j in range(3)); px[ex] = px.get(ex, 0) + v
            P.append({ex: v for ex, v in px.items() if v})
        if not any(P): return 'term vanishes identically', None, None
        low = [min(ex[j] for px in P for ex in px) for j in range(3)]         # the term is divided by the largest monomial of x dividing it (positive on the open cube)
        P[:] = [{tuple(e - l for e, l in zip(ex, low)): v for ex, v in px.items()} for px in P]
        deg = [max([deg[j]] + [ex[j] for px in P for ex in px]) for j in range(3)]
    # x_j^e = (a_j + b_j y_j)^e / den_j^e:  every term is multiplied by the same positive number prod_j den_j^deg_j
    U = [[[c * den[j] ** (deg[j] - e) for c in upoly(a[j], b[j], e)] for e in range(deg[j] + 1)] for j in range(3)]; out = {}
    for key, P in XP.items():
        out[key] = G = [[[[0] * (deg[2] + 1) for _ in range(deg[1] + 1)] for _ in range(deg[0] + 1)] for _ in range(len(P))]
        for q, px in enumerate(P):
            Gq = G[q]
            for ex, v in px.items():
                for i, c0 in enumerate(U[0][ex[0]]):
                    if not c0: continue
                    for j, c1 in enumerate(U[1][ex[1]]):
                        if not c1: continue
                        row = Gq[i][j]; w = v * c0 * c1
                        for k, c2 in enumerate(U[2][ex[2]]): row[k] += w * c2
    return None, deg, out


def bern(G, beta, k):
    """the dense polynomial G times y^beta (1 - y)^(k - beta)"""
    for j in range(3): G = cmul(G, [0] * beta[j] + upoly(1, -1, k[j] - beta[j]), j)
    return G


def psd_form(v):
    """is the quadratic form  sum v[m] q_i q_j  (QQ[m] = (i, j), i <= j) positive semidefinite?  exact (Fractions), symmetric elimination"""
    M = [[Fraction(0)] * 10 for _ in range(10)]
    for m, (i, j) in enumerate(QQ):
        if v[m]:
            if i == j: M[i][i] = Fraction(2 * v[m])
            else: M[i][j] = M[j][i] = Fraction(v[m])
    for k in range(10):
        d = M[k][k]
        if d < 0: return False
        if d == 0:
            if any(M[k][l] for l in range(10)): return False
            continue
        for a in range(k + 1, 10):
            if M[a][k]:
                f = M[a][k] / d
                for b in range(k + 1, 10): M[a][b] -= f * M[k][b]
        for a in range(k + 1, 10): M[a][k] = M[k][a] = Fraction(0)
    return True


def psd_mat(M):
    """is the symmetric matrix M (rows of Fractions) positive semidefinite?  exact, symmetric elimination (as psd_form, any size)"""
    n = len(M); M = [list(r) for r in M]
    for k in range(n):
        d = M[k][k]
        if d < 0: return False
        if d == 0:
            if any(M[k][l] for l in range(n)): return False
            continue
        for a in range(k + 1, n):
            if M[a][k]:
                f = M[a][k] / d
                for b in range(k + 1, n): M[a][b] -= f * M[k][b]
        for a in range(k + 1, n): M[a][k] = M[k][a] = Fraction(0)
    return True


def psd_slack(tot, size, lift=None):
    """tot: flat integers, index ((q * size0 + i) * size1 + j) * size2 + k = coefficient of q-monomial q, y^(i,j,k) (y in [0,1]^3).  True when  -tot  is a
    polynomial in y with positive semidefinite coefficient forms in the basis y^g (1 - y)^(n - g), n = size - 1: then tot <= 0 for every q and every y of
    the cube.  s_g = sum_{e <= g} C(n - e, g - e) a_e per axis (integers).
    lift (first-order lift of some coefficient forms, for boxes on which the slack vanishes to second order at a degenerate solution):
    {'axes': A (distinct axes, increasing), 'den': D > 0, 'data': [[base, [H_a: a in A], [N_ab: a <= b in A]], ...]} with integer 10 x 10 matrices H, N
    (N_aa symmetric) and base a coefficient index with base_a + 2 <= n_a for a in A.  With M_g the matrix of the form of index g (-tot = sum_g y^g (1-y)^(n-g)
    q^T M_g q / 2), t_a = y_a / (1 - y_a) >= 0 and v = (q, t_a q: a in A):
        y^base (1-y)^(n-base) v^T G v  =  the terms of -tot of the indices base, base + e_a, base + 2 e_a, base + e_a + e_b  with the matrices
        M_base,  (H_a + H_a^T) / D,  N_aa / D,  (N_ab + N_ab^T) / D,          G = [[M_base, H_a / D ..], [H_a^T / D, N_ab / D ..]]  (size 10 (1 + |A|)).
    The matrices (H_a + H_a^T) / D, N_aa / D, (N_ab + N_ab^T) / D of all entries are first subtracted from the forms of the indices base + e (M'_g: the
    adjusted forms); the test is: G = [[M'_base, H ..], [H^T, N ..]] is positive semidefinite for every entry (a base is used once), and M'_g is positive
    semidefinite for every index g that is not a base.  Then -tot = sum over the entries of y^base (1-y)^(n-base) v^T G v / 2 + sum over the other
    indices of y^g (1-y)^(n-g) q^T M'_g q / 2: a sum of non-negative terms on the open cube."""
    n = [s_ - 1 for s_ in size]; A = [[[[tot[((q * size[0] + i) * size[1] + j) * size[2] + k] for k in range(size[2])] for j in range(size[1])] for i in range(size[0])] for q in range(55)]
    def ax0(V, n_):                                                           # transform along the first index of a nested list
        return [[sum(comb(n_ - e, g - e) * V[e][r] for e in range(g + 1)) for r in range(len(V[0]))] for g in range(n_ + 1)]
    for q in range(55):
        Aq = A[q]
        F0 = ax0([[Aq[i][j][k] for j in range(size[1]) for k in range(size[2])] for i in range(size[0])], n[0])                 # [g0][j * size2 + k]
        F1 = [ax0([[F0[g0][j * size[2] + k] for k in range(size[2])] for j in range(size[1])], n[1]) for g0 in range(size[0])]   # [g0][g1][k]
        A[q] = [[[sum(comb(n[2] - e, g2 - e) * F1[g0][g1][e] for e in range(g2 + 1)) for g2 in range(size[2])] for g1 in range(size[1])] for g0 in range(size[0])]
    if lift is None:
        for g0 in range(size[0]):
            for g1 in range(size[1]):
                for g2 in range(size[2]):
                    v = [-A[q][g0][g1][g2] for q in range(55)]
                    if any(v) and not psd_form(v): return False
        return True
    def mat(g):                                                               # the matrix of psd_form: the form is q^T M q / 2
        M = [[Fraction(0)] * 10 for _ in range(10)]
        for m, (i, j) in enumerate(QQ):
            v = -A[m][g[0]][g[1]][g[2]]
            if v:
                if i == j: M[i][i] = Fraction(2 * v)
                else: M[i][j] = M[j][i] = Fraction(v)
        return M
    try:
        ax = lift['axes']; D = lift['den']; data = lift['data']
        if type(ax) is not list or not 1 <= len(ax) <= 3 or any(type(a) is not int or a not in (0, 1, 2) for a in ax) or ax != sorted(set(ax)): return False
        if type(D) is not int or D <= 0 or type(data) is not list: return False
        k = len(ax); pairs = [(a, b) for a in range(k) for b in range(a, k)]; bases = {}; adj = {}
        isint = lambda Mx: type(Mx) is list and len(Mx) == 10 and all(type(r) is list and len(r) == 10 and all(type(x) is int for x in r) for r in Mx)
        e = lambda a: tuple(int(j == ax[a]) for j in range(3)); vadd = lambda x, y_: tuple(p + q_ for p, q_ in zip(x, y_))
        def bump(idx, Mx):
            cur = adj.setdefault(idx, [[Fraction(0)] * 10 for _ in range(10)])
            for i in range(10):
                for j in range(10): cur[i][j] += Mx[i][j]
        for ent in data:
            base, H, N = ent
            if type(base) is not list or len(base) != 3 or any(type(x) is not int for x in base) or any(not 0 <= base[j] <= n[j] for j in range(3)) or any(base[a] + 2 > n[a] for a in ax): return False
            base = tuple(base)
            if base in bases or type(H) is not list or len(H) != k or type(N) is not list or len(N) != len(pairs) or not all(isint(Mx) for Mx in H + N): return False
            if any(N[pairs.index((a, a))][i][j] != N[pairs.index((a, a))][j][i] for a in range(k) for i in range(10) for j in range(i)): return False
            bases[base] = (H, N)
            for a in range(k): bump(vadd(base, e(a)), [[Fraction(H[a][i][j] + H[a][j][i], D) for j in range(10)] for i in range(10)])
            for (a, b), Nx in zip(pairs, N):
                if a == b: bump(vadd(base, vadd(e(a), e(a))), [[Fraction(Nx[i][j], D) for j in range(10)] for i in range(10)])
                else: bump(vadd(base, vadd(e(a), e(b))), [[Fraction(Nx[i][j] + Nx[j][i], D) for j in range(10)] for i in range(10)])
        adjusted = lambda g: [[mg - ag for mg, ag in zip(rm, ra)] for rm, ra in zip(mat(g), adj[g])] if g in adj else mat(g)
        for base, (H, N) in bases.items():
            G = [[Fraction(0)] * (10 * (1 + k)) for _ in range(10 * (1 + k))]; M0 = adjusted(base)
            for i in range(10):
                for j in range(10): G[i][j] = M0[i][j]
            for a in range(k):
                for i in range(10):
                    for j in range(10): G[i][10 * (1 + a) + j] = G[10 * (1 + a) + j][i] = Fraction(H[a][i][j], D)
            for (a, b), Nx in zip(pairs, N):
                for i in range(10):
                    for j in range(10):
                        G[10 * (1 + a) + i][10 * (1 + b) + j] = Fraction(Nx[i][j], D)
                        if a != b: G[10 * (1 + b) + j][10 * (1 + a) + i] = Fraction(Nx[i][j], D)
            if not psd_mat(G): return False
    except (KeyError, TypeError, ValueError, IndexError): return False
    for g0 in range(size[0]):
        for g1 in range(size[1]):
            for g2 in range(size[2]):
                g = (g0, g1, g2)
                if g in bases: continue
                M = adjusted(g)
                if any(any(r) for r in M) and not psd_mat(M): return False
    return True


def frame_tot(tot, size, fr, lo=None, hi=None):
    """the sum of a box in the coordinates of a frame: (error, None, None) or (None, tot', size').
    fr = {'B': 4 x 4 integers with det != 0} and either  'W': 4 rows of 3 exponents 0..8  or  'w': 4 integers 0..8 with 'v': an axis or 'm': 3 exponents 0..8
    (the same as W[I][j] = w[I] m[j], 'v': m = e_v).  Q = (D B)^T Q' (D B), D = diag(Z^W_I), Z^e = prod_j (den_j x_j)^e_j: positive multiples of monomials in
    the box coordinates x_j = lo_j + (hi_j - lo_j) y_j (den_j: common denominator of lo_j, hi_j).  The coefficients are  q_m = sum_n S[m][n] Z^om[n] q'_n
    (m = (a, b), n = (I, J) in PAIRS; S[m][n] = B[I][a] B[J][b] + B[J][a] B[I][b] [I != J], om[n] = W_I + W_J).  In the open box every x_j > 0, the map
    q' -> q is invertible (det(D B) != 0), so every q there is S q' for some q' and tot(q, y) = tot'(q', y).  tot' is returned in the layout of tot
    (q-monomials QQ of q', y^(i, j, k)), the size along axis j grown by 4 max_I W[I][j]."""
    try:
        B = [[int(x) for x in r] for r in fr['B']]
        if len(B) != 4 or any(len(r) != 4 for r in B) or any(type(x) is not int for r in fr['B'] for x in r): return 'bad frame', None, None
        if 'W' in fr:
            if 'w' in fr or 'm' in fr or 'v' in fr or len(fr['W']) != 4 or any(len(r) != 3 for r in fr['W']) or any(type(x) is not int or not 0 <= x <= 8 for r in fr['W'] for x in r): return 'bad frame', None, None
            W = [[int(x) for x in r] for r in fr['W']]
            if not any(any(r) for r in W): return 'bad frame', None, None
        else:
            w = [int(x) for x in fr['w']]
            if len(w) != 4 or any(type(x) is not int or not 0 <= x <= 8 for x in fr['w']): return 'bad frame', None, None
            if 'm' in fr:
                mx = [int(x) for x in fr['m']]
                if len(mx) != 3 or any(type(x) is not int or not 0 <= x <= 8 for x in fr['m']) or not any(mx) or 'v' in fr: return 'bad frame', None, None
            else:
                v = fr['v']
                if v not in (0, 1, 2): return 'bad frame', None, None
                mx = [int(j == v) for j in range(3)]
            W = [[w[I] * mx[j] for j in range(3)] for I in range(4)]
    except (KeyError, TypeError, ValueError): return 'bad frame', None, None
    lo = [Fraction(0)] * 3 if lo is None else [Fraction(x) for x in lo]; hi = [Fraction(1)] * 3 if hi is None else [Fraction(x) for x in hi]
    if any(not 0 <= l < h for l, h in zip(lo, hi)): return 'bad frame', None, None
    d = 0
    for c in range(4):                                                    # det B by the first row
        m3 = [[r[k] for k in range(4) if k != c] for r in B[1:]]
        d += (-1) ** c * B[0][c] * (m3[0][0] * (m3[1][1] * m3[2][2] - m3[1][2] * m3[2][1]) - m3[0][1] * (m3[1][0] * m3[2][2] - m3[1][2] * m3[2][0]) + m3[0][2] * (m3[1][0] * m3[2][1] - m3[1][1] * m3[2][0]))
    if d == 0: return 'frame is not invertible', None, None
    S = [[B[I][a] * B[J][b] + (B[J][a] * B[I][b] if I != J else 0) for (I, J) in PAIRS] for (a, b) in PAIRS]; om = [tuple(W[I][j] + W[J][j] for j in range(3)) for (I, J) in PAIRS]
    za = []; zb = []
    for j in range(3): den = lcm(lo[j].denominator, hi[j].denominator); za.append(int(lo[j] * den)); zb.append(int((hi[j] - lo[j]) * den))
    zc = {}
    def zpow(e):                                                          # Z^e = sum zpow(e)[(e0, e1, e2)] y^(e0, e1, e2)
        if e not in zc:
            uni = [[comb(e[j], t) * za[j] ** (e[j] - t) * zb[j] ** t for t in range(e[j] + 1)] for j in range(3)]
            zc[e] = {(e0, e1, e2): uni[0][e0] * uni[1][e1] * uni[2][e2] for e0 in range(len(uni[0])) for e1 in range(len(uni[1])) for e2 in range(len(uni[2])) if uni[0][e0] and uni[1][e1] and uni[2][e2]}
        return zc[e]
    vadd = lambda e, f: (e[0] + f[0], e[1] + f[1], e[2] + f[2])
    QP = {pr: n for n, pr in enumerate(QQ)}; size2 = [size[j] + 4 * max(W[I][j] for I in range(4)) for j in range(3)]; n2 = size2[0] * size2[1] * size2[2]; out = [0] * (55 * n2)
    if np is not None and not os.environ.get('PVPY'):                    # the same substitution on whole coefficient arrays (object arrays: exact integers)
        T = np.array(tot, dtype=object).reshape(55, *size); acc = {}
        for (n1, n2_) in QQ:
            for p_, (m1, m2) in enumerate(QQ):
                c = S[m1][n1] * S[m2][n2_] + (S[m1][n2_] * S[m2][n1] if n1 != n2_ else 0)
                if c and T[p_].any():
                    key = (QP[(n1, n2_)], vadd(om[n1], om[n2_])); acc[key] = c * T[p_] if key not in acc else acc[key] + c * T[p_]
        O = np.zeros((55, *size2), dtype=object)
        for (p2, sh), A_ in acc.items():
            if not A_.any(): continue
            for (e0, e1, e2), ze in zpow(sh).items(): O[p2, e0:e0 + size[0], e1:e1 + size[1], e2:e2 + size[2]] += ze * A_
        return None, [int(v) for v in O.reshape(-1)], size2
    st = [size[1] * size[2], size[2], 1]; st2 = [size2[1] * size2[2], size2[2], 1]; nyz = size[0] * size[1] * size[2]
    for p_, (m1, m2) in enumerate(QQ):
        blk = tot[p_ * nyz:(p_ + 1) * nyz]
        if not any(blk): continue
        contrib = {}                                                      # (pair of q', exponent of Z) -> integer coefficient
        for n1 in range(10):
            a1 = S[m1][n1]; b1 = S[m2][n1]
            if not a1 and not b1: continue
            for n2_ in range(n1, 10):
                c = a1 * S[m2][n2_] + (b1 * S[m1][n2_] if (n1 != n2_ and m1 != m2) else 0) if m1 != m2 else (a1 * S[m1][n2_] * (2 if n1 != n2_ else 1))
                if c: kk = (QP[(n1, n2_)], vadd(om[n1], om[n2_])); contrib[kk] = contrib.get(kk, 0) + c
        for f, val in enumerate(blk):
            if not val: continue
            i0 = f // st[0]; j0 = (f // st[1]) % size[1]; k0 = f % size[2]; base = i0 * st2[0] + j0 * st2[1] + k0 * st2[2]
            for (p2, sh), c in contrib.items():
                cv = c * val; o = p2 * n2 + base
                for (e0, e1, e2), ze in zpow(sh).items(): out[o + e0 * st2[0] + e1 * st2[1] + e2 * st2[2]] += cv * ze
    return None, out, size2


def box_identity(TM, E, lo, hi, cert, psd=False, lift=None, hs=()):
    """error or None: the identity of the box, expanded exactly as a polynomial in (q, y) with integer coefficients.
    hs: the divisor splits (json [h, sigma]) on the path of the box in its tree (tree_refute); a divisor term ['H', h, sigma, p, term] is accepted only
    for one of them, and at a realization in the open box where sigma h > 0 holds for all of them it is positive (R, S: non-negative) like its term.
    psd=True (certificate with slack): instead of  sum = 0  the sum must be  -(a polynomial with positive semidefinite Bernstein coefficient forms)  (psd_slack):
    then the sum is <= 0 at every q and every point of the box, while at a realization in the open box every term is positive (R, S: non-negative) and
    every multiplier y^beta (1 - y)^(k - beta) is positive, so the sum is > 0.
    psd = a frame (dict, see frame_tot): the same test for the sum written in the coordinates q' of the frame; at a realization (q, y) in the open box
    q = S(y_v) q' for some q', and the sum equals tot'(q', y) <= 0.
    lift (with psd): the slack test of psd_slack with first-order lifts of some coefficient forms."""
    def slack_err(tot, size):
        if type(psd) is dict:
            e_, tot, size = frame_tot(tot, size, psd, lo, hi)
            if e_: return e_
        return None if psd_slack(tot, size, lift) else 'slack is not positive semidefinite'
    if lift is not None and (not psd or type(lift) is not dict): return 'bad lift'
    ent = {}; cl = 1
    for e in cert:
        if len(e) != 4: return 'bad certificate entry'
        term, beta, k, c = e; c = num(c)
        if c <= 0 or len(beta) != 3 or len(k) != 3 or any(type(x) is not int for x in list(beta) + list(k)) or any(not 0 <= x <= y for x, y in zip(beta, k)): return 'bad multiplier'
        if type(term) is list and term and term[0] == 'H' and (len(term) != 5 or json.dumps([term[1], term[2]]) not in hs): return 'divisor term outside its split'
        ent.setdefault(json.dumps(term), [term, []])[1].append((tuple(beta), tuple(k), c)); cl = lcm(cl, c.denominator)
    if not ent: return 'identity fails'
    cub = [term[0] == 'C' for term, _ in ent.values()]; NQ = 220 if any(cub) else 55
    if any(cub):                                                         # cubic identity: every term is a row of the case times a valid term; plain identities only
        if not all(cub): return 'terms of degree two and three in one identity'
        if psd or lift is not None: return 'cubic identity with slack'
        if all(term[2][0] in ('R', 'S') for term, _ in ent.values()): return 'identity of signature and square terms only'
    if all((term[4] if term[0] == 'H' else term)[0] in ('R', 'S') for term, _ in ent.values()): return 'identity of signature and square terms only'      # R, S >= 0 only: one strictly positive term is needed
    err, deg, G = box_terms(TM, E, lo, hi, [term for term, _ in ent.values()])
    if err: return err
    mk = [max(k[j] for _, es in ent.values() for _, k, _ in es) for j in range(3)]; size = [deg[j] + mk[j] + 1 for j in range(3)]
    grp = os.environ.get('PVGROUP') or ('1' if len(cert) > 40 * len(ent) else '0')      # grouped expansion for certificates with many entries per term
    if np is not None and not os.environ.get('PVPY') and grp == '1':
        # the same expansion grouped by term: P_t = sum over the entries of the term of c y^beta (1 - y)^(k - beta) (an integer polynomial in y, exact), then
        # sum_t G_t P_t (products of integer polynomials, exact Python integers in object arrays)
        T = np.zeros((NQ, *size), dtype=object)
        for key, (term, es) in ent.items():
            Gn = np.array(G[key], dtype=object)
            if Gn.shape != (NQ, deg[0] + 1, deg[1] + 1, deg[2] + 1): return 'bad term array'
            P = np.zeros((mk[0] + 1, mk[1] + 1, mk[2] + 1), dtype=object)
            for beta, k, c in es:
                us = [np.array([0] * beta[j] + upoly(1, -1, k[j] - beta[j]), dtype=object) for j in range(3)]
                P[:len(us[0]), :len(us[1]), :len(us[2])] += int(c * cl) * np.multiply.outer(np.multiply.outer(us[0], us[1]), us[2])
            for e in zip(*np.nonzero(P)):
                T[:, e[0]:e[0] + deg[0] + 1, e[1]:e[1] + deg[1] + 1, e[2]:e[2] + deg[2] + 1] += P[e] * Gn
        tot = [int(v) for v in T.reshape(-1)]
        if psd: return slack_err(tot, size)
        return 'identity fails' if any(tot) else None
    if np is not None and not os.environ.get('PVPY'):
        # the same expansion with arrays: machine integers only where no entry can leave them (every entry of G y^beta (1 - y)^(k - beta), and every
        # partial sum on the way, is at most max|G| 2^(k_1 + k_2 + k_3) in absolute value), Python integers otherwise; the sum itself in Python integers
        tot = [0] * (NQ * size[0] * size[1] * size[2])
        for key, (term, es) in ent.items():
            mx = max(abs(v) for Gq in G[key] for Gi in Gq for Gij in Gi for v in Gij); kmax = max(sum(k) for _, k, _ in es)
            Gn = np.array(G[key], dtype=np.int64 if (mx << kmax) < 2 ** 62 else object)
            if Gn.shape != (NQ, deg[0] + 1, deg[1] + 1, deg[2] + 1): return 'bad term array'
            for beta, k, c in es:
                R = Gn
                for j in range(3):
                    u = [0] * beta[j] + upoly(1, -1, k[j] - beta[j]); shp = list(R.shape); shp[j + 1] += len(u) - 1; Rn = np.zeros(shp, dtype=R.dtype); sl = [slice(None)] * 4
                    for d, cc in enumerate(u):
                        if cc: sl[j + 1] = slice(d, d + R.shape[j + 1]); Rn[tuple(sl)] += cc * R
                    R = Rn
                ci = int(c * cl); nz = np.nonzero(R); flat = ((nz[0] * size[0] + nz[1]) * size[1] + nz[2]) * size[2] + nz[3]
                for f, v in zip(flat.tolist(), R[nz].tolist()): tot[f] += ci * v
        if psd: return slack_err(tot, size)
        return 'identity fails' if any(tot) else None
    tot = [[[[0] * size[2] for _ in range(size[1])] for _ in range(size[0])] for _ in range(NQ)]
    for key, (term, es) in ent.items():
        for beta, k, c in es:
            R = bern(G[key], beta, k); ci = int(c * cl)
            for q in range(NQ):
                for i, Ri in enumerate(R[q]):
                    for j, Rij in enumerate(Ri):
                        row = tot[q][i][j]
                        for k_, v in enumerate(Rij):
                            if v: row[k_] += ci * v
    if psd: return slack_err([tot[q][i][j][k] for q in range(NQ) for i in range(size[0]) for j in range(size[1]) for k in range(size[2])], size)
    if any(v for T in tot for Ti in T for Tij in Ti for v in Tij): return 'identity fails'
    return None


def sector_A(perm):
    """the sector chart of a cube corner for the order x_a <= x_b <= x_c, (a, b, c) = perm:  x_a = y0 y1 y2, x_b = y1 y2, x_c = y2  (rows of A: exponents of y in x_j; det 1)"""
    A = [None] * 3; A[perm[0]] = [1, 1, 1]; A[perm[1]] = [0, 1, 1]; A[perm[2]] = [0, 0, 1]; return A


def tiles_in(boxes, top):
    """boxes inside the box [0, top], no two with a common interior point, total volume that of [0, top]: the closed boxes cover it"""
    vol = 0
    for n, (lo, hi) in enumerate(boxes):
        if len(lo) != 3 or len(hi) != 3 or not all(0 <= l < h <= t for l, h, t in zip(lo, hi, top)): return False
        vol += (hi[0] - lo[0]) * (hi[1] - lo[1]) * (hi[2] - lo[2])
        for lo2, hi2 in boxes[:n]:
            if all(max(l, l2) < min(h, h2) for l, h, l2, h2 in zip(lo, hi, lo2, hi2)): return False
    return vol == top[0] * top[1] * top[2]


def sectors_refute(TM, E, lo, hi, sec):
    """error or None: a corner cube [0, h]^3 of a chart, split into the six sector charts.  For x in (0, h]^3 with x_a <= x_b <= x_c:  y2 = x_c in (0, h],
    y1 = x_b / x_c, y0 = x_a / x_b in (0, 1],  x = y^A (sector_A): the six images of [0, 1] x [0, 1] x [0, h] cover (0, h]^3.  y -> y^A is a diffeomorphism of the open
    orthant (A unimodular), the gap monomials are u = x^E = y^(E A): every y-box is a box of the toric chart E A, checked by box_identity like any box."""
    if not (all(l == 0 for l in lo) and hi[0] == hi[1] == hi[2] and 0 < hi[0] <= 1): return 'sector split of a box that is not a corner cube'
    if type(sec) is not list or len(sec) != 6: return 'sector split: six sectors needed'
    try: perms = [tuple(s_['perm']) for s_ in sec]
    except (KeyError, TypeError): return 'sector split: bad sector'
    if sorted(perms) != sorted(itertools.permutations(range(3))): return 'sector split: the sectors are not the six orders'
    h = hi[0]
    for s_, perm in zip(sec, perms):
        A = sector_A(perm); E2 = [[sum(E[g][j] * A[j][k] for j in range(3)) for k in range(3)] for g in range(4)]
        try: bx = [([Fraction(x) for x in b['lo']], [Fraction(x) for x in b['hi']]) for b in s_['boxes']]
        except (ValueError, ZeroDivisionError, KeyError, TypeError): return 'sector split: bad box'
        if not tiles_in(bx, [Fraction(1), Fraction(1), h]): return 'sector split: the boxes do not tile [0,1] x [0,1] x [0,h]'
        for (l2, h2), b in zip(bx, s_['boxes']):
            if type(b.get('cert')) is not list: return 'sector split: bad certificate'
            err = box_identity(TM, E2, l2, h2, b['cert'])
            if err: return err
    return None


def split_A(s_, l_):
    """the piece x_s <= x_l of a cube corner:  x_s = y_s y_l,  x_l = y_l,  x_c = y_c  (rows of A: exponents of y in x_j; det 1)"""
    A = [[int(j == k) for k in range(3)] for j in range(3)]; A[s_][l_] = 1; return A


def split_refute(TM, E, lo, hi, cert):
    """error or None: a corner cube [0, h]^3 of a chart split along x_a = x_b into two pieces.  For x in (0, h]^3 with x_s <= x_l ({s, l} = {a, b}, c the third axis):
    y_l = x_l in (0, h],  y_s = x_s / x_l in (0, 1],  y_c = x_c in (0, h],  x = y^A (split_A): the two images of the y-regions cover (0, h]^3.  y -> y^A is a
    diffeomorphism of the open orthant (A unimodular), the gap monomials are u = x^E = y^(E A): every y-box is a box of the toric chart E A (box_identity)."""
    if not (all(l == 0 for l in lo) and hi[0] == hi[1] == hi[2] and 0 < hi[0] <= 1): return 'split of a box that is not a corner cube'
    try: a, b = [int(v) for v in cert['split']]; pieces = cert['pieces']
    except (KeyError, TypeError, ValueError): return 'split: bad description'
    if not (a in (0, 1, 2) and b in (0, 1, 2) and a != b) or type(pieces) is not list or len(pieces) != 2: return 'split: bad description'
    h = hi[0]
    for (s_, l_), boxes in zip(((a, b), (b, a)), pieces):
        A = split_A(s_, l_); E2 = [[sum(E[g][j] * A[j][k] for j in range(3)) for k in range(3)] for g in range(4)]; top = [h, h, h]; top[s_] = Fraction(1)
        try: bx = [([Fraction(x) for x in q['lo']], [Fraction(x) for x in q['hi']]) for q in boxes]
        except (ValueError, ZeroDivisionError, KeyError, TypeError): return 'split: bad box'
        if not tiles_in(bx, top): return 'split: the boxes do not tile the region of a piece'
        for (l2, h2), q in zip(bx, boxes):
            if type(q.get('cert')) is not list: return 'split: bad certificate'
            err = box_identity(TM, E2, l2, h2, q['cert'])
            if err: return err
    return None


def tiles_region(boxes, rlo, rhi):
    """boxes inside the box [rlo, rhi], no two with a common interior point, total volume that of [rlo, rhi]: the closed boxes cover it"""
    vol = 0
    for n, (l, h) in enumerate(boxes):
        if len(l) != 3 or len(h) != 3 or not all(a <= x < y <= b for x, y, a, b in zip(l, h, rlo, rhi)): return False
        vol += (h[0] - l[0]) * (h[1] - l[1]) * (h[2] - l[2])
        for l2, h2 in boxes[:n]:
            if all(max(x, x2) < min(y, y2) for x, y, x2, y2 in zip(l, h, l2, h2)): return False
    return vol == (rhi[0] - rlo[0]) * (rhi[1] - rlo[1]) * (rhi[2] - rlo[2])


def tree_refute(TM, E, rlo, rhi, node, A=None, depth=0, hs=()):
    """error or None: the region [rlo, rhi] of a chart, in coordinates y with x = y^A (A = identity at the box of the chart), refuted through a tree.
    {'split': [a, b], 'children': [n0, n1]}: needs rlo_a = rlo_b = 0 and rhi_a = rhi_b.  For y in the region with y_a, y_b > 0: if y_a <= y_b, then
    w_a = y_a / y_b in (0, 1], w_b = y_b, other w = y (y = w^split_A(a, b)): n0 covers the region with rhi_a replaced by 1 in the chart x = w^(A split_A(a, b));
    if y_b <= y_a, n1 likewise with a and b exchanged.  {'cut': [a, c]}: rlo_a < c < rhi_a, children = the two parts.  {'boxes': [...]}: boxes tiling the
    region, each refuted with the gap exponents E A (u = x^E = y^(E A)) by box_identity (an identity, or {'psd': ..., 'frame': ...}).
    {'flip': b, 'children': [n0]}: n0 refutes the region in the coordinates w with y_b = 1 - w_b (flip_refute, at the end of the file).
    {'hsplit': h, 'children': [n0, n1]}: h = [[e, c], ...] a nonzero homogeneous polynomial in the gaps (integer coefficients); n0 refutes the region where h > 0,
    n1 where h < 0: below n0 (n1) the box identities may contain divisor terms ['H', h, 1 (-1), p, term] (box_identity, hs = the splits on the path).
    A realization is an open set of points with every x_j > 0, so some of it lies in the open interior of a leaf box, where the box certificate excludes it
    (below divisor splits: an open set inside {h = 0} is empty, so some of it also has sigma h > 0 for every split on the path of that leaf)."""
    if depth > 24 or type(node) is not dict: return 'tree: bad node'
    A = A or [[int(j == k) for k in range(3)] for j in range(3)]
    if 'split' in node:
        try: a, b = [int(v) for v in node['split']]; ch = node['children']
        except (KeyError, TypeError, ValueError): return 'tree: bad split'
        if not (a in (0, 1, 2) and b in (0, 1, 2) and a != b) or type(ch) is not list or len(ch) != 2: return 'tree: bad split'
        if not (rlo[a] == 0 and rlo[b] == 0 and rhi[a] == rhi[b]): return 'tree: split of a region that is not square at the corner'
        for (s_, l_), c_ in zip(((a, b), (b, a)), ch):
            S_ = split_A(s_, l_); A2 = [[sum(A[j][k] * S_[k][m] for k in range(3)) for m in range(3)] for j in range(3)]; h2 = list(rhi); h2[s_] = Fraction(1)
            err = tree_refute(TM, E, list(rlo), h2, c_, A2, depth + 1, hs)
            if err: return err
        return None
    if 'cut' in node:
        try: a = int(node['cut'][0]); c = Fraction(node['cut'][1]); ch = node['children']
        except (KeyError, TypeError, ValueError, ZeroDivisionError, IndexError): return 'tree: bad cut'
        if a not in (0, 1, 2) or not rlo[a] < c < rhi[a] or type(ch) is not list or len(ch) != 2: return 'tree: bad cut'
        h0 = list(rhi); h0[a] = c; l1 = list(rlo); l1[a] = c
        return tree_refute(TM, E, list(rlo), h0, ch[0], A, depth + 1, hs) or tree_refute(TM, E, l1, list(rhi), ch[1], A, depth + 1, hs)
    if 'hsplit' in node:
        try: h = node['hsplit']; ch = node['children']; hp = {tuple(int(v) for v in e): int(c) for e, c in h}
        except (KeyError, TypeError, ValueError): return 'tree: bad divisor split'
        hp = {e: c for e, c in hp.items() if c}
        if type(ch) is not list or len(ch) != 2 or not hp or any(len(e) != 4 or min(e) < 0 for e in hp) or len({sum(e) for e in hp}) != 1: return 'tree: bad divisor split'
        for sg, c_ in zip((1, -1), ch):
            err = tree_refute(TM, E, list(rlo), list(rhi), c_, A, depth + 1, tuple(hs) + (json.dumps([h, sg]),))
            if err: return err
        return None
    if 'pchart' in node:
        if A != [[int(j == k) for k in range(3)] for j in range(3)] or hs: return 'tree: polynomial chart below a monomial chart or a divisor split'
        return pchart_refute(TM, E, list(rlo), list(rhi), node)
    if 'flip' in node:
        if hs: return 'tree: reflection below a divisor split'
        return flip_refute(TM, [[sum(E[g][j] * A[j][k] for j in range(3)) for k in range(3)] for g in range(4)], [{_unit(j): 1} for j in range(3)], list(rlo), list(rhi), node, depth)
    if 'boxes' in node:
        try: bx = [([Fraction(x) for x in q['lo']], [Fraction(x) for x in q['hi']]) for q in node['boxes']]
        except (ValueError, ZeroDivisionError, KeyError, TypeError): return 'tree: bad box'
        if not tiles_region(bx, rlo, rhi): return 'tree: the boxes do not tile the region'
        E2 = [[sum(E[g][j] * A[j][k] for j in range(3)) for k in range(3)] for g in range(4)]
        for (l2, h2), q in zip(bx, node['boxes']):
            c_ = q.get('cert')
            if type(c_) is list: err = box_identity(TM, E2, l2, h2, c_, hs=hs)
            elif type(c_) is dict and type(c_.get('psd')) is list and ('frame' not in c_ or type(c_['frame']) is dict) and ('lift' not in c_ or type(c_['lift']) is dict): err = box_identity(TM, E2, l2, h2, c_['psd'], c_['frame'] if 'frame' in c_ else True, c_.get('lift'), hs)
            else: return 'tree: bad certificate'
            if err: return err
        return None
    return 'tree: bad node'


def boxes_refute(TM, trees):
    """error or None: the charts of the file cover the chamber, the boxes of every chart tile its cube, and every box is excluded"""
    if type(trees) is not list or not trees: return 'no charts'
    pars = []
    for tr in trees:
        par = tr.get('par'); nodes, E = chart(par)
        if nodes is None: return 'bad chart tree'
        try: bx = [([Fraction(x) for x in b['lo']], [Fraction(x) for x in b['hi']]) for b in tr['boxes']]
        except (ValueError, ZeroDivisionError, KeyError, TypeError): return 'bad box'
        if not tiles(bx): return 'boxes do not tile the cube of a chart'
        for (lo, hi), b in zip(bx, tr['boxes']):
            if type(b.get('cert')) is dict and 'tree' in b['cert']: err = tree_refute(TM, E, lo, hi, b['cert']['tree'])          # a tree of monomial charts, cuts and box tilings
            elif type(b.get('cert')) is dict and 'psd' in b['cert']: err = box_identity(TM, E, lo, hi, b['cert']['psd'], b['cert']['frame'] if type(b['cert'].get('frame')) is dict else True, b['cert'].get('lift')) if type(b['cert']['psd']) is list and ('frame' not in b['cert'] or type(b['cert']['frame']) is dict) and ('lift' not in b['cert'] or type(b['cert']['lift']) is dict) else 'bad certificate'      # identity with a PSD slack (in a frame)
            elif type(b.get('cert')) is dict and 'split' in b['cert']: err = split_refute(TM, E, lo, hi, b['cert'])      # a corner cube split along x_a = x_b
            elif type(b.get('cert')) is dict: err = sectors_refute(TM, E, lo, hi, b['cert'].get('sectors'))          # a corner cube split into sector charts
            else: err = box_identity(TM, E, lo, hi, b['cert'])
            if err: return err
        pars.append(par)
    if not charts_cover(pars): return 'charts do not cover the chamber'
    return None


def verify_part(A0, p, chiflag, D):
    """one gauge (permutation p, None = identity): enumerate its cases, check the certificates of the listed cases.
    returns (error, None) or (None, {key: all its cases certified}) over the keys of ALL cases of this gauge"""
    if p is None: p = list(range(6))
    if sorted(p) != list(range(6)): return 'bad permutation', None
    A = dict(A0); A['C'] = {p[c]: L for c, L in A0['C'].items()}; A['X'] = {v: (p[a], p[b]) for v, (a, b) in A0['X'].items()}; A['S'] = {(v, p[o]): s for (v, o), s in A0['S'].items()}
    T = qlp.tdata(A); chi.MIXED = chiflag == 2
    cs = list(chi.cases(A, T) if chiflag else pcert.cases(T))
    cross = {tuple(sorted(ab)) for ab in A['X'].values()}; non = {ab for ab in itertools.combinations(range(6), 2) if ab not in cross}      # crossing pairs: the pairs of circles with common vertices
    assert cross == set(T['pairs']) and non == set(T['non']) and all(sum(1 for ab in A['X'].values() if tuple(sorted(ab)) == c) == 2 for c in cross)
    index = {(tuple(order), tuple(tau), tuple(bits)): n for n, (order, tau, bits, Fr, rows) in enumerate(cs)}
    if len(index) != len(cs): return 'repeated case in the enumeration', None
    good = set()
    for Dc in D:
        n = index.get((tuple(Dc['order']), tuple(Dc['tau']), tuple(Dc['bits'])))
        if n is None: return 'certified case is not a case of this gauge', None
        order, tau, bits, Fr, rows = cs[n]
        if not frame_agrees(order): return 'frame convention mismatch', None
        lin, inside = valid_rows(rows)
        if 'trees' in Dc:                                               # toric charts of the chamber (see boxes_refute)
            err = boxes_refute(Terms(order, subdiv.I4, lin, inside, cross, non, arc_rows(rows)), Dc['trees'])
            if err: return err, None
            good.add(n); continue
        have = set()
        for cone in Dc['cones']:
            M = cone['M']
            if len(M) != 4 or any(len(r) != 4 or any(type(x) is not int or x < 0 for x in r) for r in M): return 'bad cone', None
            TM = Terms(order, M, lin, inside, cross, non, arc_rows(rows)); tot = {}; npos = 0
            for term, mu, c in cone['cert']:
                c = num(c); mu = tuple(mu)
                if c <= 0 or len(mu) != 4 or any(type(e) is not int or e < 0 for e in mu): return 'bad multiplier', None
                if not term or term[0] in ('C', 'H'): return 'cubic or divisor term in a cone certificate', None      # H (sigma h > 0) is valid below a divisor split only (24 Dec 2026)
                err, F = TM.get(term)
                if err: return err, None
                npos += term[0] not in ('R', 'S')                         # R, S >= 0 only: one strictly positive term is needed
                for e, poly in enumerate(F):
                    for k, v in poly.items():
                        kk = (e,) + tuple(a + b for a, b in zip(k, mu)); t = tot.get(kk, 0) + c * v
                        if t: tot[kk] = t
                        else: tot.pop(kk, None)
            if not npos or tot: return 'identity fails', None
            have.add(tuple(map(tuple, M)))
        if not covered(subdiv.I4, have): return 'cones do not cover the chamber', None
        good.add(n)
    keys = {}
    for n, (order, tau, bits, Fr, rows) in enumerate(cs):
        k = case_key(order, tau, p); keys[k] = keys.get(k, True) and n in good
    return None, keys


def verify(i, A):
    """the arrangement is refuted when every key of the first gauge is refuted in some gauge of the certificate (all its cases there certified, or the
    key does not occur there).  One-gauge files ('perm', 'cases') are the special case of a single part."""
    gc.disable()                              # a certificate is a tree of lists and dicts (no cycles); collections during and after the load walk all of it (100854: 20 GB, hours)
    try:
        fn = f'{CERTDIR}/{i}.json.gz'; pieces = sorted(glob.glob(fn + '.part[0-9][0-9]'))
        if os.path.exists(fn) or not pieces:
            with gzip.open(fn, 'rt') as f: C = json.load(f)
        else:                                 # a file above the size limit of the repository is stored in pieces <id>.json.gz.part00, .part01, ..: the file is their concatenation
            raw = b''.join(open(p, 'rb').read() for p in pieces); C = json.loads(gzip.decompress(raw)); del raw
    except OSError: return 'no certificate file'
    finally: gc.freeze(); gc.enable()
    if C.get('id') != i or C.get('class') != 'prod': return 'id / class mismatch'
    NUMS[:] = C.get('nums') or []
    chiflag = int(C.get('chi', 0)); subdiv.VSPLIT = int(C.get('vsplit', 0))
    if chiflag not in (0, 1, 2): return 'bad chi flag'
    parts = C['parts'] if 'parts' in C else [{'perm': C.get('perm'), 'cases': C['cases']}]
    if not parts: return 'no parts'
    res = []
    for part in parts:
        err, keys = verify_part(A, part.get('perm'), chiflag, part['cases'])
        if err: return err
        res.append(keys)
    if not res[0]: return 'no cases'
    for k in res[0]:
        if not any(keys.get(k, True) for keys in res): return 'a case key is not refuted in any gauge'
    return None


# ---- polynomial charts (tree node 'pchart'; producer explore/fresh/divisor, 19 Dec 2026) ----------------------------------------------------------------
# Node {'pchart': {'G': [g0, g1, g2, g3], 'phi': [p0, p1, p2], 'content': [axes]}, 'region': [lo, hi], 'tree': wnode}  on a region R = [rlo, rhi] of a
# tree chart (gaps g(x) = x^E, root gap 1).  G_a are polynomials in w = (w0, w1, w2) with integer coefficients, phi_j polynomials in x with rational
# coefficients (json [[exponents, "p/q"], ...]).  Checked exactly:
#   (1) G_a(phi(x)) = m(x) x^(E_a) for every gap a, as polynomials in x, with m = G_root(phi(x));
#   (2) m has nonnegative Bernstein coefficients on R, not all 0 (so m > 0 on the open R);
#   (3) every phi_j has its Bernstein coefficients on R in [lo_j, hi_j] of 'region' (so phi(R) lies in the closed w-box);
#   (4) the Jacobian determinant of phi is a nonzero polynomial;
#   (5) wnode ('cut' / 'boxes' nodes in w) tiles the w-box; every box has lo_j >= 0 on the content axes and its identity holds (box_identity with the
#       terms written in w: g = G(w), each term divided by the largest monomial of the content axes dividing all its coefficients).
# Why this excludes R: the realizations with chart point in the open R form a nonempty open set U if any; the Jacobian is nonzero on a dense open part of U,
# so phi(U) contains an open set, which meets the interior of a leaf w-box B.  At w = phi(x) in int B the gap vector is G(w) = m(x) g(x), m(x) > 0, so every
# term at (q, G(w)) is m(x)^deg times its value at (q, g(x)): positive (R, S: >= 0); the content monomials are positive on int B; so the identity of B, a sum
# of positive multipliers times these terms, would be > 0 at a realization -- it is 0.


class PolyChart:
    def __init__(s, G, content, E=None):
        s.G = G; s.content = tuple(content); s.cache = {}; s.E = E           # E: G holds the three coordinates x of the chart with the gap exponents E instead of the four gaps (flip_refute)
    def mono(s, al):
        al = tuple(al)
        if al not in s.cache:
            r = {(0, 0, 0): 1}
            for a, k in enumerate(al):
                for _ in range(k): r = _pm(r, s.G[a])
            s.cache[al] = r
        return s.cache[al]


def _pm(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            e = tuple(i + j for i, j in zip(a, b)); r[e] = r.get(e, 0) + x * y
    return {e: c for e, c in r.items() if c}


def box_terms(TM, E, lo, hi, terms):
    """prodverify.box_terms, and the same for a PolyChart E (terms written in w, content division only along E.content)"""
    if not isinstance(E, PolyChart): return _box_terms_mono(TM, E, lo, hi, terms)
    if any(lo[j] < 0 for j in E.content): return 'content division along an axis with lo < 0', None, None
    return _pbox_fast(TM, E.mono, E.content, lo, hi, terms, upoly, E.E)


def _pbox_fast(TM, Gm, content, lo, hi, terms, upoly, E=None):
    """exact terms in the polynomial chart as dense integer arrays [q][i][j][k] (same result as the loop version): power-basis arrays in w per term,
    content division along the content axes, then the box substitution w_j = (a_j + b_j y_j) / den_j by one integer matrix per axis (numpy object arrays).
    E given (flip_refute): the term is first written in the coordinates x of the chart with the gap exponents E and divided by its largest monomial of x"""
    import numpy as np
    den = [lcm(l.denominator, h.denominator) for l, h in zip(lo, hi)]; a = [int(l * d) for l, d in zip(lo, den)]; b = [int((h - l) * d) for l, h, d in zip(lo, hi, den)]
    XP = {}; deg = [0, 0, 0]
    for term in terms:
        err, F = TM.get(term)
        if err: return err, None, None
        if len({sum(k) for poly in F for k in poly}) > 1: return 'term is not homogeneous in the gaps', None, None
        if len(F) != len(TM.get(terms[0])[1]): return 'terms of different degree in the quadric', None, None
        if E is not None: F = _in_x(F, E)
        P = []
        for poly in F:
            px = {}
            for k, v in poly.items():
                for e, c in Gm(k).items(): px[e] = px.get(e, 0) + v * c
            P.append({e: c for e, c in px.items() if c})
        if not any(P): return 'term vanishes identically', None, None
        low = [min(e[j] for px in P for e in px) if j in content else 0 for j in range(3)]
        P = [{tuple(e_ - l for e_, l in zip(e, low)): v for e, v in px.items()} for px in P]; XP[json.dumps(term)] = P
        deg = [max([deg[j]] + [e[j] for px in P for e in px]) for j in range(3)]
    U = []
    for j in range(3):                                                         # U[j][e, i] = coefficient of y^i in (a + b y)^e den^(deg - e)
        M = np.zeros((deg[j] + 1, deg[j] + 1), dtype=object)
        for e in range(deg[j] + 1):
            for i, c in enumerate(upoly(a[j], b[j], e)): M[e, i] = c * den[j] ** (deg[j] - e)
        U.append(M)
    out = {}
    for key, P in XP.items():
        A = np.zeros((len(P), deg[0] + 1, deg[1] + 1, deg[2] + 1), dtype=object)
        for q, px in enumerate(P):
            for e, v in px.items(): A[(q,) + e] = v
        A = np.tensordot(A, U[0], axes=([1], [0]))                              # (q, e1, e2, i)
        A = np.tensordot(A, U[1], axes=([1], [0]))                              # (q, e2, i, j)
        A = np.tensordot(A, U[2], axes=([1], [0]))                              # (q, i, j, k)
        out[key] = [[[[int(v) for v in row] for row in Ai] for Ai in Aq] for Aq in A]
    return None, deg, out


def _in_x(F, E):
    """the polynomials F (in the gaps) of a term in the coordinates x of the chart g = x^E, divided by the largest monomial of x dividing all of them"""
    P = []
    for poly in F:
        px = {}
        for k, v in poly.items(): ex = tuple(sum(k[g] * E[g][j] for g in range(4)) for j in range(3)); px[ex] = px.get(ex, 0) + v
        P.append({ex: v for ex, v in px.items() if v})
    if not any(P): return P
    low = [min(ex[j] for px in P for ex in px) for j in range(3)]
    return [{tuple(e - l for e, l in zip(ex, low)): v for ex, v in px.items()} for px in P]


def _parse_poly(P, n, rational):
    """json [[exponents, coefficient], ...] -> dict, or None"""
    try:
        out = {}
        for e, c in P:
            e = tuple(int(v) for v in e); c = Fraction(c) if rational else int(c)
            if len(e) != n or min(e) < 0: return None
            out[e] = out.get(e, 0) + c
        return {e: c for e, c in out.items() if c}
    except (TypeError, ValueError, ZeroDivisionError): return None


def _compose(G, phi):
    """G(phi(x)) for G a dict in w, phi three dicts in x"""
    r = {}
    for e, c in G.items():
        t = {(0, 0, 0): Fraction(c)}
        for j, k in enumerate(e):
            for _ in range(k): t = _pm(t, phi[j])
        for f, v in t.items(): r[f] = r.get(f, 0) + v
    return {f: v for f, v in r.items() if v}


def _bernstein(p, lo, hi):
    """Bernstein coefficients (list) of the polynomial p (dict in x) on the box [lo, hi] (per axis degree = degree of p)"""
    n = [max([e[j] for e in p] + [0]) for j in range(3)]; Y = {}
    for e, c in p.items():                                                     # x_j = lo_j + (hi_j - lo_j) y_j
        t = {(0, 0, 0): c}
        for j in range(3):
            lin = {}
            if lo[j]: lin[tuple(int(k == j) * 0 for k in range(3))] = lo[j]
            lin[tuple(int(k == j) for k in range(3))] = hi[j] - lo[j]
            for _ in range(e[j]): t = _pm(t, lin)
        for f, v in t.items(): Y[f] = Y.get(f, 0) + v
    import itertools as it
    out = []
    for k in it.product(*[range(n[j] + 1) for j in range(3)]):               # b_k = sum_{i <= k} prod_j C(k_j, i_j) / C(n_j, i_j) a_i
        v = Fraction(0)
        for i, a in Y.items():
            if all(i[j] <= k[j] for j in range(3)): v += a * Fraction(comb(k[0], i[0]) * comb(k[1], i[1]) * comb(k[2], i[2]), comb(n[0], i[0]) * comb(n[1], i[1]) * comb(n[2], i[2]))
        out.append(v)
    return out


def _deriv(p, j):
    return {tuple(e[k] - (k == j) for k in range(3)): c * e[j] for e, c in p.items() if e[j]}


def pchart_refute(TM, E, rlo, rhi, node):
    """error or None (see the comment block above)"""
    try:
        pc = node['pchart']; Gs = [_parse_poly(g, 3, False) for g in pc['G']]; phi = [_parse_poly(f, 3, True) for f in pc['phi']]; content = [int(v) for v in pc.get('content', [])]
        wlo = [Fraction(v) for v in node['region'][0]]; whi = [Fraction(v) for v in node['region'][1]]; wn = node['tree']
    except (KeyError, TypeError, ValueError, ZeroDivisionError, IndexError): return 'pchart: bad node'
    if len(Gs) != 4 or len(phi) != 3 or any(g is None or not g for g in Gs) or any(f is None for f in phi) or len(wlo) != 3 or len(whi) != 3 or any(c not in (0, 1, 2) for c in content):
        return 'pchart: bad node'
    if not all(l < h for l, h in zip(wlo, whi)): return 'pchart: bad region'
    root = [a for a in range(4) if not any(E[a])]
    if len(root) != 1: return 'pchart: chart without a unique root gap'
    m = _compose(Gs[root[0]], phi)
    for a in range(4):                                                       # (1)
        lhs = _compose(Gs[a], phi); rhs = {tuple(e[j] + E[a][j] for j in range(3)): c for e, c in m.items()}
        if lhs != rhs: return 'pchart: G(phi(x)) is not m(x) g(x)'
    bm = _bernstein(m, rlo, rhi)                                             # (2)
    if min(bm) < 0 or max(bm) <= 0: return 'pchart: the factor m is not positive on the region'
    for j in range(3):                                                       # (3)
        bj = _bernstein(phi[j] or {(0, 0, 0): Fraction(0)}, rlo, rhi)
        if min(bj) < wlo[j] or max(bj) > whi[j]: return 'pchart: phi(region) is not inside the w-box'
    J = [[_deriv(phi[j], k) for k in range(3)] for j in range(3)]             # (4)
    det = {}
    for perm, sg in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
        t = _pm(_pm(J[0][perm[0]], J[1][perm[1]]), J[2][perm[2]])
        for e, c in t.items(): det[e] = det.get(e, 0) + sg * c
    if not any(det.values()): return 'pchart: the Jacobian of phi vanishes identically'
    PC = PolyChart(Gs, content)
    return _wtree(TM, PC, wlo, whi, wn, 0)


def _wtree(TM, PC, rlo, rhi, node, depth):
    if depth > 24 or type(node) is not dict: return 'pchart: bad w-node'
    if 'cut' in node:
        try: a = int(node['cut'][0]); c = Fraction(node['cut'][1]); ch = node['children']
        except (KeyError, TypeError, ValueError, ZeroDivisionError, IndexError): return 'pchart: bad cut'
        if a not in (0, 1, 2) or not rlo[a] < c < rhi[a] or type(ch) is not list or len(ch) != 2: return 'pchart: bad cut'
        h0 = list(rhi); h0[a] = c; l1 = list(rlo); l1[a] = c
        return _wtree(TM, PC, list(rlo), h0, ch[0], depth + 1) or _wtree(TM, PC, l1, list(rhi), ch[1], depth + 1)
    if 'boxes' in node:
        try: bx = [([Fraction(x) for x in q['lo']], [Fraction(x) for x in q['hi']]) for q in node['boxes']]
        except (ValueError, ZeroDivisionError, KeyError, TypeError): return 'pchart: bad box'
        if not tiles_region(bx, rlo, rhi): return 'pchart: the boxes do not tile the w-region'
        for (l2, h2), q in zip(bx, node['boxes']):
            if type(q.get('cert')) is not list: return 'pchart: bad certificate'
            if any(e and type(e[0]) is list and e[0] and e[0][0] == 'H' for e in q['cert']): return 'pchart: divisor terms are not allowed in a polynomial chart'
            err = box_identity(TM, PC, l2, h2, q['cert'])
            if err: return err
        return None
    return 'pchart: bad w-node'


# ---- reflected charts (tree node 'flip'; producer explore/fresh/flip, 22 Dec 2026) --------------------------------------------------------------------
# Node {'flip': b, 'children': [n0]} on a region R = [rlo, rhi] of a monomial chart with coordinates x (gaps g = x^E), 0 <= rlo_b, rhi_b <= 1: new coordinates
# w with x_b = 1 - w_b, the other ones unchanged; n0 refutes the region [1 - rhi_b, 1 - rlo_b] of w_b.  Below it the old coordinates are three polynomials
# x = X(w) with integer coefficients, and the nodes 'flip', 'split', 'cut', 'boxes' have the same meaning as in tree_refute, in the coordinates w
# ('split' [a, b]: w_s = v_s v_l, w_l = v_l).  E.g. flip b, split [a, b] is the blow-up of the edge {x_a = 0, x_b = 1}: x_a <= 1 - x_b in the first child
# (x_b = 1 - v_b, x_a = v_a v_b), x_a >= 1 - x_b in the second one (x_a = v_a, x_b = 1 - v_a v_b).
# Terms on a leaf box (box_terms with PolyChart(X, (0, 1, 2), E)): the term is written in x, divided by its largest monomial of x, then x = X(w) is
# substituted and the result is divided by its largest monomial of w.
# Why this excludes R: every substitution maps the open region of the new coordinates diffeomorphically onto an open subset of the open region of the old
# ones; the images of the open leaf boxes are disjoint from each other and leave out only finitely many surfaces.  A realization gives a nonempty open set of
# points of the open R (q moves in an open set as well), so one of them is the image of a point w of an open leaf box.  There w_j > 0 (all regions lie in
# [0, inf)^3) and x_j = X_j(w) > 0, so both monomials are positive and every term keeps its sign: positive (R, S: >= 0).  The identity of the box, a sum
# of positive multipliers times these terms, would be > 0 -- it is 0.


def _unit(j): return tuple(int(k == j) for k in range(3))


def flip_refute(TM, E, X, rlo, rhi, node, depth):
    """error or None: the region [rlo, rhi] of the coordinates w, x = X(w) (three integer polynomials), g = x^E (see the comment block above)"""
    if depth > 24 or type(node) is not dict: return 'flip: bad node'
    if min(rlo) < 0: return 'flip: region outside the positive octant'
    def sub(Y): return [{e: int(c) for e, c in _compose(p, Y).items()} for p in X]
    Y = [{_unit(j): 1} for j in range(3)]
    if 'flip' in node:
        try: b = int(node['flip']); ch = node['children']
        except (KeyError, TypeError, ValueError): return 'flip: bad reflection'
        if b not in (0, 1, 2) or type(ch) is not list or len(ch) != 1: return 'flip: bad reflection'
        if rhi[b] > 1: return 'flip: reflection of a region beyond 1'
        Y[b] = {(0, 0, 0): 1, _unit(b): -1}; l2 = list(rlo); h2 = list(rhi); l2[b] = 1 - rhi[b]; h2[b] = 1 - rlo[b]
        return flip_refute(TM, E, sub(Y), l2, h2, ch[0], depth + 1)
    if 'split' in node:
        try: a, b = [int(v) for v in node['split']]; ch = node['children']
        except (KeyError, TypeError, ValueError): return 'flip: bad split'
        if not (a in (0, 1, 2) and b in (0, 1, 2) and a != b) or type(ch) is not list or len(ch) != 2: return 'flip: bad split'
        if not (rlo[a] == 0 and rlo[b] == 0 and rhi[a] == rhi[b]): return 'flip: split of a region that is not square at the corner'
        for (s_, l_), c_ in zip(((a, b), (b, a)), ch):
            Z = list(Y); Z[s_] = {tuple(p + q for p, q in zip(_unit(s_), _unit(l_))): 1}; h2 = list(rhi); h2[s_] = Fraction(1)
            err = flip_refute(TM, E, sub(Z), list(rlo), h2, c_, depth + 1)
            if err: return err
        return None
    if 'cut' in node:
        try: a = int(node['cut'][0]); c = Fraction(node['cut'][1]); ch = node['children']
        except (KeyError, TypeError, ValueError, ZeroDivisionError, IndexError): return 'flip: bad cut'
        if a not in (0, 1, 2) or not rlo[a] < c < rhi[a] or type(ch) is not list or len(ch) != 2: return 'flip: bad cut'
        h0 = list(rhi); h0[a] = c; l1 = list(rlo); l1[a] = c
        return flip_refute(TM, E, X, list(rlo), h0, ch[0], depth + 1) or flip_refute(TM, E, X, l1, list(rhi), ch[1], depth + 1)
    if 'boxes' in node:
        try: bx = [([Fraction(x) for x in q['lo']], [Fraction(x) for x in q['hi']]) for q in node['boxes']]
        except (ValueError, ZeroDivisionError, KeyError, TypeError): return 'flip: bad box'
        if not tiles_region(bx, rlo, rhi): return 'flip: the boxes do not tile the region'
        PC = PolyChart(X, (0, 1, 2), E)
        for (l2, h2), q in zip(bx, node['boxes']):
            if type(q.get('cert')) is not list: return 'flip: bad certificate'
            err = box_identity(TM, PC, l2, h2, q['cert'])                    # hs = (): divisor terms are refused
            if err: return err
        return None
    return 'flip: bad node'


if __name__ == '__main__':
    ids = [int(x.split()[0]) for x in sys.stdin if x.strip()]; B = hyp_lp.blocks(ids, 6); ok = 0
    for i in ids:
        try: r = verify(i, B[i])
        except AssertionError as e: r = 'assertion: ' + str(e)
        if r is None: ok += 1; print(6, i, 'prod', flush=True)
        else: print(i, 'REJECTED:', r, file=sys.stderr, flush=True)
    print(f'prodverify: {ok} of {len(ids)} verified', file=sys.stderr)
