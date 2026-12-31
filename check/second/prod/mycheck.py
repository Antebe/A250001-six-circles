"""mycheck: my own complete checker of a product certificate (proofs/prod/<id>.json.gz), written from the paper and from my reading of the
format; it uses no code of the repository.  Checked:
 (1) cases and keys: my own enumeration of the cases of every gauge of the file (myframe, with my implementation of the orientation rules);
     a certified case of the file refutes those of my cases with the same chamber and signs in which ALL its terms are valid by my rules
     (check_terms.valid); every key of the first gauge must have, in some gauge, all its cases refuted (or none);
 (2) the cover: charts (24 orders of the gaps), tilings of the cube by boxes, the regions of trees (split, cut, polynomial charts, reflections),
     cones (leaves of an edge bisection of the chamber);
 (3) every identity  sum c * multiplier * term = 0  expanded exactly (python-flint fmpz_mpoly), terms built by myterms from my frame, the chart
     and box substitutions done here; slack certificates: -sum has positive semidefinite Bernstein coefficient forms (in a frame if given).
usage: mycheck.py ID [ID ...]   (env MC_KEEP=1 keeps the split files)  -> one JSON line per id"""
import sys, os, json, itertools, time, math
from fractions import Fraction
from math import comb, lcm, gcd
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import flint
import myarr, myframe, myterms, mycert
from myvalid import valid as term_valid

SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; CODES = myarr.load_codes(SIX + '/check/work/data/arr_6.txt')
CY = flint.fmpz_mpoly_ctx.get(('y0', 'y1', 'y2', 'z'), 'lex')          # box coordinates and z = index of the q-monomial
CW = flint.fmpz_mpoly_ctx.get(('w0', 'w1', 'w2'), 'lex')
CU = flint.fmpz_mpoly_ctx.get(('u0', 'u1', 'u2', 'u3', 'z'), 'lex')

class Fail(Exception): pass

def need(cond, msg):
    if not cond: raise Fail(msg)

def frac(x):
    try: return Fraction(x)
    except (ValueError, TypeError, ZeroDivisionError): raise Fail('bad number ' + repr(x)[:40])

# ---------------- coefficients ----------------
class Coef:
    def __init__(self, nums): self.nums = nums
    def __call__(self, c):
        if type(c) is str and c.startswith('#'):
            need(self.nums is not None, 'reference to nums without nums'); j = int(c[1:]); need(0 <= j < len(self.nums), 'bad nums index'); c = self.nums[j]
        v = frac(c) if type(c) is str else (Fraction(c) if type(c) is int else None)
        need(v is not None, 'bad coefficient'); need(v > 0, 'coefficient not positive'); return v

# ---------------- polynomials in the box coordinates ----------------
def gpoly_items(p):
    return [(tuple(e), int(c)) for e, c in p.terms()]

def mono_map(T, E):
    """term polynomials in g -> dicts in 3 coordinates w via g_a = w^(E[a]); divided by the largest monomial of w dividing all"""
    out = []
    for comp in T:
        d = {}
        for e, c in gpoly_items(comp):
            ex = tuple(sum(e[a] * E[a][j] for a in range(4)) for j in range(3)); d[ex] = d.get(ex, 0) + c
        out.append({k: v for k, v in d.items() if v})
    need(any(out), 'term vanishes identically')
    low = [min(k[j] for d in out for k in d) for j in range(3)]
    return [{tuple(a - b for a, b in zip(k, low)): v for k, v in d.items()} for d in out]

def compose_dicts(D, Xs):
    """dict polys in 3 variables x, x_j = Xs[j] (fmpz_mpoly in CW) -> list of fmpz_mpoly in w"""
    pw = [[CW.from_dict({(0, 0, 0): 1})] for _ in range(3)]
    def power(j, e):
        while len(pw[j]) <= e: pw[j].append(pw[j][-1] * Xs[j])
        return pw[j][e]
    out = []
    for d in D:
        acc = CW.from_dict({})
        for k, v in d.items(): acc += v * power(0, k[0]) * power(1, k[1]) * power(2, k[2])
        out.append(acc)
    return out

def content_div(polys, axes):
    """fmpz_mpoly list (CW) -> dicts, divided by the largest monomial in the given axes dividing all"""
    ds = [{tuple(e): int(c) for e, c in p.terms()} for p in polys]
    need(any(ds), 'term vanishes identically')
    low = [min(k[j] for d in ds for k in d) if j in axes else 0 for j in range(3)]
    return [{tuple(a - b for a, b in zip(k, low)): v for k, v in d.items()} for d in ds]

def upoly(a, b, e):
    r = [1]
    for _ in range(e): r = [(r[i] * a if i < len(r) else 0) + (r[i - 1] * b if i else 0) for i in range(len(r) + 1)]
    return r

def to_box(dicts, lo, hi, Dg):
    """w_j = lo_j + (hi_j - lo_j) y_j = (a_j + b_j y_j)/den_j; every monomial times prod den_j^Dg_j (Dg_j >= its degree): fmpz_mpoly in CY with z^m"""
    den = [lcm(l.denominator, h.denominator) for l, h in zip(lo, hi)]; a = [int(l * d) for l, d in zip(lo, den)]; b = [int((h - l) * d) for l, h, d in zip(lo, hi, den)]
    U = [[[c * den[j] ** (Dg[j] - e) for c in upoly(a[j], b[j], e)] for e in range(Dg[j] + 1)] for j in range(3)]
    out = {}
    for m, d in enumerate(dicts):
        for k, v in d.items():
            need(all(k[j] <= Dg[j] for j in range(3)), 'degree bound')
            for i0, c0 in enumerate(U[0][k[0]]):
                if not c0: continue
                for i1, c1 in enumerate(U[1][k[1]]):
                    if not c1: continue
                    w = v * c0 * c1
                    for i2, c2 in enumerate(U[2][k[2]]):
                        if c2: key = (i0, i1, i2, m); out[key] = out.get(key, 0) + w * c2
    return CY.from_dict({k: v for k, v in out.items() if v})

BERN = {}
def bern(beta, k):
    key = (tuple(beta), tuple(k))
    if key not in BERN:
        u = [[0] * beta[j] + upoly(1, -1, k[j] - beta[j]) for j in range(3)]
        BERN[key] = CY.from_dict({(i, j, l, 0): x * y * z for i, x in enumerate(u[0]) if x for j, y in enumerate(u[1]) if y for l, z in enumerate(u[2]) if z})
    return BERN[key]

# ---------------- slack: Bernstein coefficient forms ----------------
def psd_sym(M):
    """M symmetric (list of lists of Fractions): positive semidefinite?  exact elimination"""
    n = len(M); A = [list(r) for r in M]
    for k in range(n):
        d = A[k][k]
        if d < 0: return False
        if d == 0:
            if any(A[k][l] != 0 for l in range(k, n)): return False
            continue
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / d
                for j in range(k + 1, n): A[i][j] -= f * A[k][j]
        for i in range(k + 1, n): A[i][k] = A[k][i] = Fraction(0)
    return True

def slack_ok(F, n):
    """F: fmpz_mpoly in CY (z = q-monomial index, 55 quadratic monomials QQ).  True if -F = sum_g y^g (1-y)^(n-g) Phi_g(q) with every Phi_g >= 0"""
    coef = {}
    for e, c in F.terms():
        need(all(e[j] <= n[j] for j in range(3)), 'slack: degree above the Bernstein degree'); coef[tuple(e)] = -int(c)
    # per q-monomial a dense array, transformed along each axis: s_g = sum_{e <= g} C(n - e, g - e) a_e
    by_m = {}
    for (i, j, l, m), c in coef.items(): by_m.setdefault(m, {})[(i, j, l)] = c
    S = {}
    for m, d in by_m.items():
        A = d
        for ax in range(3):
            B = {}
            for key, c in A.items():
                e = key[ax]
                for g in range(e, n[ax] + 1):
                    k2 = list(key); k2[ax] = g; k2 = tuple(k2); B[k2] = B.get(k2, 0) + comb(n[ax] - e, g - e) * c
            A = {k: v for k, v in B.items() if v}
        for key, c in A.items(): S.setdefault(key, {})[m] = c
    for key, form in S.items():
        M = [[Fraction(0)] * 10 for _ in range(10)]
        for m, c in form.items():
            i, j = myterms.QQ[m]
            if i == j: M[i][i] += c
            else: M[i][j] += Fraction(c, 2); M[j][i] += Fraction(c, 2)
        if not psd_sym(M): return False
    return True

def frame_sub(F, fr, lo, hi):
    """F (quadratic form in q, coefficients polynomials in y) written in q' with Q = (D B)^T Q' (D B), D = diag(Z^(W_I)), Z_j = a_j + b_j y_j"""
    try:
        B = fr['B']; need(type(B) is list and len(B) == 4 and all(type(r) is list and len(r) == 4 and all(type(x) is int for x in r) for r in B), 'bad frame B')
        if 'W' in fr: W = fr['W']; need(not any(k in fr for k in ('w', 'm', 'v')), 'bad frame'); need(type(W) is list and len(W) == 4 and all(type(r) is list and len(r) == 3 and all(type(x) is int and x >= 0 for x in r) for r in W), 'bad frame W')
        else:
            w = fr['w']; need(type(w) is list and len(w) == 4 and all(type(x) is int and x >= 0 for x in w), 'bad frame w')
            if 'm' in fr: mx = fr['m']; need('v' not in fr and type(mx) is list and len(mx) == 3 and all(type(x) is int and x >= 0 for x in mx), 'bad frame m')
            else: v = fr['v']; need(v in (0, 1, 2) and type(v) is int, 'bad frame v'); mx = [int(j == v) for j in range(3)]
            W = [[w[I] * mx[j] for j in range(3)] for I in range(4)]
    except KeyError: raise Fail('bad frame')
    need(myframe.det4(B) != 0, 'frame not invertible')
    den = [lcm(l.denominator, h.denominator) for l, h in zip(lo, hi)]; a = [int(l * d) for l, d in zip(lo, den)]; b = [int((h - l) * d) for l, h, d in zip(lo, hi, den)]
    Zj = [CY.from_dict({(0, 0, 0, 0): a[0], (1, 0, 0, 0): b[0]}), CY.from_dict({(0, 0, 0, 0): a[1], (0, 1, 0, 0): b[1]}), CY.from_dict({(0, 0, 0, 0): a[2], (0, 0, 1, 0): b[2]})]
    def Zp(e): return Zj[0] ** e[0] * Zj[1] ** e[1] * Zj[2] ** e[2]
    P = myterms.PAIRS
    # q_m = sum_n S[m][n] Z^(W_I + W_J) q'_n,  n = (I, J)
    Sm = [[B[I][aa] * B[J][bb] + (B[J][aa] * B[I][bb] if I != J else 0) for (I, J) in P] for (aa, bb) in P]
    lin = [[(Sm[m][n] * Zp([W[P[n][0]][j] + W[P[n][1]][j] for j in range(3)])) if Sm[m][n] else None for n in range(10)] for m in range(10)]
    # F = sum_p F_p(y) q_{m1} q_{m2}  ->  sum F_p (sum_n1 lin[m1][n1] q'_n1)(sum_n2 lin[m2][n2] q'_n2)
    Fp = {}
    for e, c in F.terms():
        e = tuple(e); m = e[3]; Fp.setdefault(m, {})[(e[0], e[1], e[2], 0)] = int(c)
    out = CY.from_dict({})
    for p_, d in Fp.items():
        m1, m2 = myterms.QQ[p_]; Fy = CY.from_dict(d)
        for n1 in range(10):
            if lin[m1][n1] is None: continue
            for n2 in range(10):
                if lin[m2][n2] is None: continue
                zz = CY.from_dict({(0, 0, 0, myterms.QI[(min(n1, n2), max(n1, n2))]): 1})
                out += Fy * lin[m1][n1] * lin[m2][n2] * zz
    return out, [4 * max(W[I][j] for I in range(4)) for j in range(3)]

# ---------------- one box ----------------
class Chart:
    """how the gaps depend on the coordinates w of a box: kind 'mono' (g = w^E), 'poly' (g = G(w), content axes), 'flip' (g = x^E, x = X(w))"""
    def __init__(self, kind, E=None, Gs=None, content=(), Xs=None): self.kind, self.E, self.Gs, self.content, self.Xs = kind, E, Gs, tuple(content), Xs

def term_dicts(ct, desc, chart):
    T = ct.term(desc); deg = {sum(e) for comp in T for e, c in comp.terms()}
    need(len(deg) == 1, 'term is not homogeneous in the gaps')
    if chart.kind == 'mono': return mono_map(T, chart.E)
    if chart.kind == 'flip': return content_div(compose_dicts(mono_map(T, chart.E), chart.Xs), (0, 1, 2))
    # poly: g = G(w)
    polys = [comp.compose(*chart.Gs, ctx=CW) if not comp.is_zero() else CW.from_dict({}) for comp in T]
    return content_div(polys, chart.content)

def box_identity(ct, chart, lo, hi, ents, coef, psd=None, stats=None):
    """ents: [term, beta, k, c]; psd None (identity), True (slack), dict (slack in a frame)"""
    need(type(ents) is list and ents, 'empty identity')
    groups = {}; L = 1
    for e in ents:
        need(type(e) is list and len(e) == 4, 'bad entry'); t, beta, k, c = e
        need(type(beta) is list and type(k) is list and len(beta) == 3 and len(k) == 3 and all(type(x) is int for x in beta + k) and all(0 <= x <= y for x, y in zip(beta, k)), 'bad multiplier')
        v = coef(c); key = json.dumps(t); groups.setdefault(key, [t, []])[1].append((beta, k, v)); L = lcm(L, v.denominator)
    kinds = [g[0][0] for g in groups.values()]
    cubic = [kd == 'C' for kd in kinds]
    need(all(cubic) or not any(cubic), 'terms of different degree in q')
    inner = [g[0][2][0] if g[0][0] == 'C' else g[0][0] for g in groups.values()]
    need(any(kd not in ('R', 'S') for kd in inner), 'no strictly positive term')
    if any(cubic): need(psd is None, 'cubic terms with slack')
    if chart.kind == 'poly': need(all(lo[j] >= 0 for j in chart.content), 'content axis with lo < 0')
    else: need(all(l >= 0 for l in lo), 'box outside the positive octant')
    td = {key: term_dicts(ct, g[0], chart) for key, g in groups.items()}
    nq = {len(d) for d in td.values()}; need(len(nq) == 1, 'terms of different degree')
    Dg = [max(k[j] for d in td.values() for comp in d for k in comp) for j in range(3)]
    mk = [max(k[j] for g in groups.values() for _, k, _ in g[1]) for j in range(3)]
    F = CY.from_dict({})
    for key, (t, es) in groups.items():
        P = CY.from_dict({})
        for beta, k, v in es: P += int(v * L) * bern(beta, k)
        F += P * to_box(td[key], lo, hi, Dg)
    if stats is not None: stats['entries'] += len(ents); stats['boxes'] += 1
    if psd is None:
        need(F.is_zero(), 'identity fails'); return
    n = [Dg[j] + mk[j] for j in range(3)]
    if isinstance(psd, dict):
        F, extra = frame_sub(F, psd, lo, hi); n = [n[j] + extra[j] for j in range(3)]
    need(slack_ok(F, n), 'slack is not positive semidefinite')
    if stats is not None: stats['slack'] += 1

# ---------------- regions ----------------
def tiles(boxes, rlo, rhi):
    vol = Fraction(0)
    for n, (l, h) in enumerate(boxes):
        if not all(a <= x < y <= b for x, y, a, b in zip(l, h, rlo, rhi)): return False
        vol += (h[0] - l[0]) * (h[1] - l[1]) * (h[2] - l[2])
        for l2, h2 in boxes[:n]:
            if all(max(x, x2) < min(y, y2) for x, y, x2, y2 in zip(l, h, l2, h2)): return False
    return vol == (rhi[0] - rlo[0]) * (rhi[1] - rlo[1]) * (rhi[2] - rlo[2])

def get_boxes(lst):
    need(type(lst) is list and lst, 'no boxes')
    try: return [([frac(x) for x in b['lo']], [frac(x) for x in b['hi']]) for b in lst]
    except (KeyError, TypeError): raise Fail('bad box')

def matmul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def leaf_cert(ct, chart, lo, hi, cert, sp, coef, stats):
    """a box with an identity (list) or a slack ({'psd': list, 'frame'?})"""
    if isinstance(cert, dict) and '$E' in cert: box_identity(ct, chart, lo, hi, sp.entries(cert), coef, None, stats); return
    need(isinstance(cert, dict) and 'psd' in cert and set(cert) <= {'psd', 'frame'}, 'unsupported box certificate ' + str(sorted(cert) if isinstance(cert, dict) else type(cert)))
    fr = cert.get('frame', True); need(fr is True or isinstance(fr, dict), 'bad frame')
    box_identity(ct, chart, lo, hi, sp.entries(cert['psd']), coef, fr, stats)

def tree(ct, E, A, rlo, rhi, node, sp, coef, stats, depth=0, Xs=None):
    """the region [rlo, rhi] (coordinates w); A: monomial map x = w^A below the chart (None below a reflection: x = Xs(w))"""
    need(depth < 40 and isinstance(node, dict), 'bad tree node'); stats['nodes'] += 1
    if 'split' in node:
        a, b = node['split']; ch = node['children']; need(a in (0, 1, 2) and b in (0, 1, 2) and a != b and len(ch) == 2, 'bad split')
        need(rlo[a] == 0 and rlo[b] == 0 and rhi[a] == rhi[b], 'split of a region that is not square at the corner')
        for (s, l), c in zip(((a, b), (b, a)), ch):
            h2 = list(rhi); h2[s] = Fraction(1)
            if Xs is None:
                S = [[int(i == j) for j in range(3)] for i in range(3)]; S[s][l] = 1; tree(ct, E, matmul(A, S), list(rlo), h2, c, sp, coef, stats, depth + 1)
            else:
                ys = [CW.gens()[j] for j in range(3)]; ys[s] = CW.gens()[s] * CW.gens()[l]
                tree(ct, E, None, list(rlo), h2, c, sp, coef, stats, depth + 1, [x.compose(*ys, ctx=CW) for x in Xs])
        return
    if 'cut' in node:
        a, c = node['cut'][0], frac(node['cut'][1]); ch = node['children']; need(a in (0, 1, 2) and rlo[a] < c < rhi[a] and len(ch) == 2, 'bad cut')
        h0 = list(rhi); h0[a] = c; l1 = list(rlo); l1[a] = c
        tree(ct, E, A, list(rlo), h0, ch[0], sp, coef, stats, depth + 1, Xs); tree(ct, E, A, l1, list(rhi), ch[1], sp, coef, stats, depth + 1, Xs); return
    if 'flip' in node:
        b = node['flip']; ch = node['children']; need(b in (0, 1, 2) and len(ch) == 1 and rhi[b] <= 1 and min(rlo) >= 0, 'bad flip')
        if Xs is None: Eh = matmul(E, A); X0 = list(CW.gens())
        else: Eh = E; X0 = Xs
        ys = list(CW.gens()); ys[b] = 1 - CW.gens()[b]
        l2 = list(rlo); h2 = list(rhi); l2[b] = 1 - rhi[b]; h2[b] = 1 - rlo[b]
        tree(ct, Eh, None, l2, h2, ch[0], sp, coef, stats, depth + 1, [x.compose(*ys, ctx=CW) for x in X0]); return
    if 'pchart' in node:
        need(Xs is None and A == [[int(i == j) for j in range(3)] for i in range(3)], 'polynomial chart below a split or reflection'); pchart(ct, E, rlo, rhi, node, sp, coef, stats); return
    if 'boxes' in node:
        bx = get_boxes(node['boxes']); need(tiles(bx, rlo, rhi), 'boxes do not tile the region')
        need(min(rlo) >= 0, 'region outside the positive octant')
        chart = Chart('mono', E=matmul(E, A)) if Xs is None else Chart('flip', E=E, Xs=Xs)
        for (l, h), b in zip(bx, node['boxes']): leaf_cert(ct, chart, l, h, b.get('cert'), sp, coef, stats)
        return
    raise Fail('unsupported tree node ' + str(sorted(node)))

def parse_poly(P, rational):
    need(type(P) is list, 'bad polynomial'); out = {}
    for e, c in P:
        need(type(e) is list and len(e) == 3 and all(type(x) is int and x >= 0 for x in e), 'bad exponent')
        v = frac(c) if rational else c
        if not rational: need(type(c) is int, 'bad integer coefficient')
        out[tuple(e)] = out.get(tuple(e), 0) + v
    return {k: v for k, v in out.items() if v}

def bernstein_range(p, lo, hi):
    """min and max of the Bernstein coefficients of p (dict, rational coefficients) on the box [lo, hi]: p lies between them on the box"""
    n = [max([k[j] for k in p] + [0]) for j in range(3)]
    # p in y (x = lo + (hi - lo) y), power basis
    Y = {}
    for k, c in p.items():
        t = {(0, 0, 0): Fraction(c)}
        for j in range(3):
            for _ in range(k[j]):
                t2 = {}
                for kk, v in t.items():
                    if lo[j]: t2[kk] = t2.get(kk, 0) + v * lo[j]
                    k3 = list(kk); k3[j] += 1; k3 = tuple(k3); t2[k3] = t2.get(k3, 0) + v * (hi[j] - lo[j])
                t = t2
        for kk, v in t.items(): Y[kk] = Y.get(kk, 0) + v
    vals = []
    for g in itertools.product(*[range(n[j] + 1) for j in range(3)]):        # normalized Bernstein coefficients b_g = sum_{e <= g} prod C(g,e)/C(n,e) a_e
        v = Fraction(0)
        for e, a in Y.items():
            if all(e[j] <= g[j] for j in range(3)): v += a * Fraction(comb(g[0], e[0]) * comb(g[1], e[1]) * comb(g[2], e[2]), comb(n[0], e[0]) * comb(n[1], e[1]) * comb(n[2], e[2]))
        vals.append(v)
    return min(vals), max(vals)

def pchart(ct, E, rlo, rhi, node, sp, coef, stats):
    """g = G(w) on a w-box containing phi(region), G(phi(x)) = m(x) g(x), m > 0 on the region, Jacobian of phi not identically 0"""
    pc = node['pchart']; Gd = [parse_poly(g, False) for g in pc['G']]; phi = [parse_poly(f, True) for f in pc['phi']]; content = pc.get('content', [])
    need(len(Gd) == 4 and len(phi) == 3 and all(Gd) and all(c in (0, 1, 2) for c in content), 'bad polynomial chart')
    wlo = [frac(x) for x in node['region'][0]]; whi = [frac(x) for x in node['region'][1]]; need(all(l < h for l, h in zip(wlo, whi)), 'bad w-region')
    QX = flint.fmpq_mpoly_ctx.get(('x0', 'x1', 'x2'), 'lex')
    fq = lambda v: flint.fmpq(Fraction(v).numerator, Fraction(v).denominator)
    phis = [QX.from_dict({k: fq(v) for k, v in f.items()}) if f else QX.from_dict({}) for f in phi]
    root = [a for a in range(4) if not any(E[a])]; need(len(root) == 1, 'chart without a unique root')
    Gq = [QX.from_dict({k: int(v) for k, v in g.items()}) for g in Gd]
    comp = [g.compose(*phis, ctx=QX) for g in Gq]; m = comp[root[0]]
    for a in range(4):
        xa = QX.from_dict({tuple(E[a]): 1}); need(comp[a] == m * xa, 'G(phi(x)) is not m(x) g(x)')
    mn, mx = bernstein_range({tuple(e): Fraction(int(c.p), int(c.q)) for e, c in m.terms()}, rlo, rhi); need(mn >= 0 and mx > 0, 'the factor m is not positive on the region')
    for j in range(3):
        mn, mx = bernstein_range(phi[j] or {(0, 0, 0): Fraction(0)}, rlo, rhi); need(mn >= wlo[j] and mx <= whi[j], 'phi(region) is not inside the w-box')
    J = [[phis[j].derivative(k) for k in range(3)] for j in range(3)]
    det = J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1]) - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0]) + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0])
    need(not det.is_zero(), 'the Jacobian of phi vanishes identically')
    Gs = [CW.from_dict(g) for g in Gd]
    chart = Chart('poly', Gs=Gs, content=content)
    wtree(ct, chart, wlo, whi, node['tree'], sp, coef, stats, 0)

def wtree(ct, chart, rlo, rhi, node, sp, coef, stats, depth):
    need(depth < 40 and isinstance(node, dict), 'bad w-node'); stats['nodes'] += 1
    if 'cut' in node:
        a, c = node['cut'][0], frac(node['cut'][1]); ch = node['children']; need(a in (0, 1, 2) and rlo[a] < c < rhi[a] and len(ch) == 2, 'bad w-cut')
        h0 = list(rhi); h0[a] = c; l1 = list(rlo); l1[a] = c
        wtree(ct, chart, list(rlo), h0, ch[0], sp, coef, stats, depth + 1); wtree(ct, chart, l1, list(rhi), ch[1], sp, coef, stats, depth + 1); return
    if 'boxes' in node:
        bx = get_boxes(node['boxes']); need(tiles(bx, rlo, rhi), 'w-boxes do not tile the w-region')
        for (l, h), b in zip(bx, node['boxes']):
            c = b.get('cert'); need(isinstance(c, dict) and '$E' in c, 'only plain identities in a polynomial chart')
            box_identity(ct, chart, l, h, sp.entries(c), coef, None, stats)
        return
    raise Fail('unsupported w-node ' + str(sorted(node)))

# ---------------- charts of a case ----------------
def chart_E(par):
    need(type(par) is list and len(par) == 4 and all(type(x) is int for x in par) and sorted(par)[0] == -1 and sorted(par)[1] >= 0 and max(par) <= 3, 'bad chart tree')
    root = par.index(-1); nodes = [a for a in range(4) if a != root]; E = []
    for a in range(4):
        path = []; b = a
        while b != root:
            need(b not in path, 'cycle in a chart tree'); path.append(b); b = par[b]
        E.append([int(x in path) for x in nodes])
    return E

def charts_cover(pars):
    for perm in itertools.permutations(range(4)):
        rank = {a: r for r, a in enumerate(perm)}
        if not any(all(rank[a] < rank[par[a]] for a in range(4) if par[a] != -1) for par in pars): return False
    return True

def case_trees(ct, trees, sp, coef, stats):
    need(type(trees) is list and trees, 'no charts'); pars = []
    for tr in trees:
        E = chart_E(tr['par']); bx = get_boxes(tr['boxes']); need(tiles(bx, [Fraction(0)] * 3, [Fraction(1)] * 3), 'boxes do not tile the cube of a chart')
        for (lo, hi), b in zip(bx, tr['boxes']):
            c = b.get('cert')
            if isinstance(c, dict) and 'tree' in c: need(set(c) == {'tree'}, 'bad tree certificate'); tree(ct, E, [[int(i == j) for j in range(3)] for i in range(3)], lo, hi, c['tree'], sp, coef, stats)
            else: leaf_cert(ct, Chart('mono', E=E), lo, hi, c, sp, coef, stats)
        pars.append(tr['par'])
    need(charts_cover(pars), 'charts do not cover the chamber')

def bisect(M, a, b):
    cols = [[M[i][j] for i in range(4)] for j in range(4)]; sa, sb = sum(cols[a]), sum(cols[b])
    mid = [x * sb + y * sa for x, y in zip(cols[a], cols[b])]; g = 0
    for x in mid: g = gcd(g, x)
    mid = [x // g for x in mid]; out = []
    for r in (a, b):
        c2 = [list(c) for c in cols]; c2[r] = mid; out.append(tuple(tuple(c2[j][i] for j in range(4)) for i in range(4)))
    return out

def cones_cover(leaves, M, depth=0):
    """the closed cones of the leaves cover the cone of M: M is a leaf, or some edge bisection of M has both children covered"""
    if M in leaves: return True
    if depth > 12: return False
    for a, b in itertools.combinations(range(4), 2):
        c1, c2 = bisect(M, a, b)
        if cones_cover(leaves, c1, depth + 1) and cones_cover(leaves, c2, depth + 1): return True
    return False

def case_cones(ct, order, cones, sp, coef, stats):
    need(type(cones) is list and cones, 'no cones'); leaves = set()
    for cone in cones:
        M = cone['M']; need(type(M) is list and len(M) == 4 and all(type(r) is list and len(r) == 4 and all(type(x) is int and x >= 0 for x in r) for r in M), 'bad cone')
        need(myframe.det4(M) != 0, 'degenerate cone')
        U = CU.gens(); gsub = [sum((M[a][j] * U[j] for j in range(4) if M[a][j]), CU.from_dict({})) for a in range(4)]
        ents = sp.entries(cone['cert']); need(ents, 'empty cone certificate'); F = CU.from_dict({}); npos = 0; groups = {}
        for e in ents:
            need(type(e) is list and len(e) == 3, 'bad cone entry'); t, mu, c = e
            need(type(mu) is list and len(mu) == 4 and all(type(x) is int and x >= 0 for x in mu), 'bad multiplier'); need(t and t[0] not in ('C', 'H'), 'cubic/divisor term in a cone')
            v = coef(c); groups.setdefault(json.dumps(t), [t, []])[1].append((mu, v))
        L = 1
        for t, es in groups.values():
            for mu, v in es: L = lcm(L, v.denominator)
        for key, (t, es) in groups.items():
            npos += t[0] not in ('R', 'S'); T = ct.term(t)
            P = CU.from_dict({(mu[0], mu[1], mu[2], mu[3], 0): int(v * L) for mu, v in es}) if len({tuple(mu) for mu, v in es}) == len(es) else None
            if P is None:
                d = {}
                for mu, v in es: d[tuple(mu) + (0,)] = d.get(tuple(mu) + (0,), 0) + int(v * L)
                P = CU.from_dict(d)
            G = CU.from_dict({})
            for m, comp in enumerate(T):
                if comp.is_zero(): continue
                G += comp.compose(*gsub, ctx=CU) * CU.from_dict({(0, 0, 0, 0, m): 1})
            F += P * G
        need(npos > 0, 'no strictly positive term'); need(F.is_zero(), 'cone identity fails')
        stats['cones'] += 1; stats['entries'] += len(ents); leaves.add(tuple(tuple(r) for r in M))
    I4 = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    need(cones_cover(leaves, I4), 'cones do not cover the chamber')

# ---------------- the certificate ----------------
def gather_terms(node, sp, out):
    if isinstance(node, dict):
        if '$E' in node and len(node) == 1:
            for e in sp.entries(node): out[json.dumps(e[0])] = e[0]
            return
        for v in node.values(): gather_terms(v, sp, out)
    elif isinstance(node, list):
        for v in node: gather_terms(v, sp, out)

def check(i, prefix):
    t0 = time.time()
    if os.environ.get('MC_PRESPLIT'): sp = mycert.Split(os.environ['MC_PRESPLIT'])           # test mode: an existing (possibly altered) split
    else: sp = mycert.split(i, prefix)
    sk = sp.skel; only = os.environ.get('MC_ONLY')                                             # test mode: 'part:case', identities of one case only
    need(sk.get('id') == i and sk.get('class') == 'prod', 'id / class'); coef = Coef(sp.nums)
    chif = sk.get('chi', 0); need(chif in (0, 1, 2), 'bad chi'); need(chif == 2, 'only files with both orientation rules are handled here')
    parts = sk['parts'] if 'parts' in sk else [{'perm': sk.get('perm'), 'cases': sk['cases']}]
    ai = int(os.environ.get('MC_ARR', i)); arr = myarr.Arr(CODES[ai]); rep = {'id': i, 'arr': ai, 'parts': [], 'stats': {'boxes': 0, 'entries': 0, 'slack': 0, 'nodes': 0, 'cones': 0}}
    allkeys = []
    for pn, part in enumerate(parts):
        p = part.get('perm') or list(range(6))
        if type(p) is str: p = [int(x) for x in p.split(',')] if p else list(range(6))
        need(sorted(p) == list(range(6)), 'bad permutation')
        mine = myframe.enumerate_cases(arr, p, orient=True)
        X, S, C, pairs = arr.relabel(p); cross = set(pairs); non = {pr for pr in itertools.combinations(range(6), 2) if pr not in cross}
        refuted = set(); pinfo = {'perm': p, 'cases': 0, 'my_cases': len(mine)}
        for cn, Dc in enumerate(part['cases']):
            if only and only != f'{pn}:{cn}': continue
            order, tau = tuple(Dc['order']), tuple(Dc['tau']); need(sorted(order) == list(range(5)) and len(tau) == 6, 'bad case header')
            cand = [(n, alt) for n, (o, t, alt, key) in enumerate(mine) if o == order and t == tau]
            terms = {}; gather_terms({k: v for k, v in Dc.items() if k not in ('order', 'tau', 'bits')}, sp, terms)
            ok_alts = []
            for n, alt in cand:
                V = (frozenset(myframe.linear_rows(alt)), dict(alt['inside']), cross, non, frozenset(frozenset({(P_, cP), (R_, cR)}) for P_, cP, R_, cR in alt['arcs']))
                if all(term_valid(t, V, frozenset(), {}) is None for t in terms.values()): ok_alts.append(n)
            need(ok_alts, f'part {pn} case {order} {tau}: no case of mine in which all its terms are valid')
            ct = myterms.CaseTerms(order)
            if 'cones' in Dc: case_cones(ct, order, Dc['cones'], sp, coef, rep['stats'])
            else: case_trees(ct, Dc['trees'], sp, coef, rep['stats'])
            refuted.update(ok_alts); pinfo['cases'] += 1
        keys = {}
        for n, (o, t, alt, key) in enumerate(mine): keys[key] = keys.get(key, True) and n in refuted
        allkeys.append(keys); rep['parts'].append(pinfo)
    unref = [k for k in allkeys[0] if not any(kk.get(k, True) for kk in allkeys)]
    if only: rep['only'] = only; rep['sec'] = round(time.time() - t0, 1); return rep
    need(not unref, f'{len(unref)} keys of the first gauge are not refuted in any gauge')
    rep['keys'] = len(allkeys[0]); rep['sec'] = round(time.time() - t0, 1); sp.close()
    return rep

if __name__ == '__main__':
    TMP = os.environ.get('MC_TMP') or SIX + '/check/work/prod_tmp'; os.makedirs(TMP, exist_ok=True)
    for a in sys.argv[1:]:
        i = int(a); prefix = os.path.join(TMP, f'mc{i}')
        try: r = check(i, prefix); r['ok'] = True
        except Fail as e: r = {'id': i, 'ok': False, 'why': str(e)}
        except Exception as e:
            import traceback; r = {'id': i, 'ok': False, 'why': 'exception ' + repr(e), 'tb': traceback.format_exc()[-1500:]}
        if not os.environ.get('MC_KEEP') and not os.environ.get('MC_PRESPLIT'):
            for ext in ('.skel.json', '.ent', '.terms'):
                try: os.remove(prefix + ext)
                except OSError: pass
        print(json.dumps(r), flush=True)
