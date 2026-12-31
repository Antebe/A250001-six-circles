"""Exact certificates for the angle-chasing relaxation (see angle_milp.py for the geometry).

All angles are measured in units of pi, so every constant is rational.  A *fact* is one geometric
statement (cyclic order step, common chord, tangent direction, in-circle side); each fact owns its
rows and at most one winding integer.  Pipeline per arrangement:
  1. MILP (HiGHS) says max eps <= 0;
  2. deletion filter -> a small set of facts that is still infeasible (the 'core');
  3. exact branch-and-bound on the core: every node's LP bound eps <= 0 (or LP infeasibility) is
     certified by rational multipliers lambda, checked in exact arithmetic via
        c.x = lambda.Ax + (c - A^T lambda).x >= sum_r min(l_r L_r, l_r U_r) + sum_j min(mu_j l_j, mu_j u_j)
     (all variables are boxed), and every branch splits an integer range, so the leaves cover all
     integer assignments.
Output: 'id CERT nfacts nodes' with the core written to certs/<id>.txt, or 'id NOCERT reason'.
usage: angdump3 6 < ids | python3 angle_cert3.py
"""
import sys, os, math
from fractions import Fraction as Fr

INF = float('inf')
NBOUND = 8

class Model:
    def __init__(s):
        s.lb = []; s.ub = []; s.isint = []; s.name = []
        s.facts = []          # list of (description, [row indices])
        s.rows = []           # (dict col->Fr, lo Fr or None, hi Fr or None)
        s.EPS = s.var(Fr(0), Fr(1, 20), name='eps')
    def var(s, l, u, isint=False, name=''):
        s.lb.append(Fr(l)); s.ub.append(Fr(u)); s.isint.append(isint); s.name.append(name); return len(s.lb) - 1
    def fact(s, desc, rows):
        idx = []
        for r in rows: s.rows.append(r); idx.append(len(s.rows) - 1)
        s.facts.append((desc, idx))

def build(A):
    M = Model(); half = Fr(1, 2)
    psi = {}; pos = {}
    for k, vs in A['C'].items():
        for t, v in enumerate(vs):
            psi[(k, v)] = M.var(0, 4 if t else 2, name=f'psi{k}_{v}'); pos[(k, v)] = t
    k0 = min(A['C'])
    M.ub[psi[(k0, A['C'][k0][0])]] = Fr(0)        # rotation
    for k, vs in A['C'].items():
        m = len(vs)
        for t in range(m):
            a, b = vs[t], vs[(t + 1) % m]
            lo = Fr(0) if t < m - 1 else Fr(-2)
            M.fact(f'order C{k}: v{a} before v{b}', [({psi[(k, b)]: Fr(1), psi[(k, a)]: Fr(-1), M.EPS: Fr(-1)}, lo, None)])
    def chord(k, x, y):
        c = {psi[(k, x)]: half}; c[psi[(k, y)]] = c.get(psi[(k, y)], 0) + half
        return c, half + (1 if pos[(k, y)] < pos[(k, x)] else 0)
    def lin(*terms):
        c = {}; const = Fr(0)
        for sg, (cc, k) in terms:
            for x, a in cc.items(): c[x] = c.get(x, 0) + sg * a
            const += sg * k
        return {x: a for x, a in c.items() if a != 0}, const
    def modrows(c, const, lo, hi, strict):
        """lo (+eps) <= c.x + const - 2n <= hi (-eps)"""
        n = M.var(-NBOUND, NBOUND, True, name='n')
        cc = dict(c); cc[n] = cc.get(n, 0) - 2
        if not strict: return [(cc, lo - const, hi - const)]
        r1 = dict(cc); r1[M.EPS] = Fr(-1); r2 = dict(cc); r2[M.EPS] = Fr(1)
        return [(r1, lo - const, None), (r2, None, hi - const)]
    X, T, S = A['X'], A['T'], A['S']
    pv = {}
    for v, (i, j) in X.items(): pv.setdefault((min(i, j), max(i, j)), []).append(v)
    # crossing angle at v: gam[v] = psi_hi(v) - psi_lo(v)  (mod 2), lo < hi the two curves at v
    gam = {}
    for v, (i, j) in X.items():
        lo_c, hi_c = min(i, j), max(i, j)
        enters = T[(v, hi_c)] == 1          # C_hi (CCW) enters disk of C_lo at v  <=> angle t_lo -> t_hi in (0,1)
        L, H = (Fr(0), Fr(1)) if enters else (Fr(1), Fr(2))
        g = M.var(L, H, name=f'gam{v}'); gam[v] = (g, lo_c, hi_c)
        n = M.var(-3, 3, True, name='n')
        rows = [({psi[(hi_c, v)]: Fr(1), psi[(lo_c, v)]: Fr(-1), g: Fr(-1), n: Fr(-2)}, Fr(0), Fr(0)),
                ({g: Fr(1), M.EPS: Fr(-1)}, L, None), ({g: Fr(1), M.EPS: Fr(1)}, None, H)]
        M.fact(f'tangent at v{v}: C{hi_c} {"enters" if enters else "leaves"} disk C{lo_c}', rows)
    def tdiff(v, p, q):
        """psi_q(v) - psi_p(v) (mod 2) as coefficient dict in gam"""
        g, lo_c, hi_c = gam[v]
        return {g: Fr(1)} if (p, q) == (lo_c, hi_c) else {g: Fr(-1)}
    def same(k, x, y, w):
        """w * (psi_k(y) - psi_k(x))"""
        c = {psi[(k, y)]: w}; c[psi[(k, x)]] = c.get(psi[(k, x)], 0) - w
        return {z: a for z, a in c.items() if a != 0}
    def addc(*ds):
        c = {}
        for d in ds:
            for x, a in d.items(): c[x] = c.get(x, 0) + a
        return {x: a for x, a in c.items() if a != 0}
    def wrap(k, x, y): return 1 if pos[(k, y)] < pos[(k, x)] else 0
    for (i, j), vs in pv.items():
        if len(vs) != 2: continue
        v, w = vs
        # theta_i(v->w) - theta_j(v->w) = (psi_i(w)-psi_i(v))/2 - (psi_j(w)-psi_j(v))/2 + (psi_i(v)-psi_j(v)) + wraps
        c = addc(same(i, v, w, half), same(j, v, w, -half), tdiff(v, j, i))
        k = Fr(wrap(i, v, w) - wrap(j, v, w))
        M.fact(f'common chord v{v}v{w} of C{i},C{j}', modrows(c, k, Fr(0), Fr(0), False))
    for s_, (i, j) in X.items():
        for k in A['C']:
            if k in (i, j) or (s_, k) not in S: continue
            inside = S[(s_, k)] == 1
            cyc = A['C'][k]; m = len(cyc)
            for a in pv.get((min(i, k), max(i, k)), []):
                for b in pv.get((min(j, k), max(j, k)), []):
                    if a == b: continue
                    rs = [r for r in cyc if r not in (a, b)]
                    if not rs: continue
                    r = rs[0]
                    pa, pb, pr = pos[(k, a)], pos[(k, b)], pos[(k, r)]
                    bra = ((pr - pb) % m) < ((pa - pb) % m)
                    # E = th_k(r->a) - th_k(r->b) + th_j(s->b) - th_i(s->a)
                    #   = (psi_k(a)-psi_k(b))/2 + (psi_j(b)-psi_j(s))/2 - (psi_i(a)-psi_i(s))/2 + (psi_j(s)-psi_i(s)) + wraps
                    c = addc(same(k, b, a, half), same(j, s_, b, half), same(i, s_, a, -half), tdiff(s_, i, j))
                    kk = Fr(wrap(k, r, a) - wrap(k, r, b) + wrap(j, s_, b) - wrap(i, s_, a))
                    lo, hi = (Fr(0), Fr(1)) if inside == bra else (Fr(1), Fr(2))
                    M.fact(f'v{s_} {"inside" if inside else "outside"} C{k} (via v{a} on C{i}, v{b} on C{j}, v{r})',
                           modrows(c, kk, lo, hi, True))
    # face turning numbers (Hopf): bounded face, boundary traversed with the face on the left: total turning = 2 (units pi)
    if not os.environ.get('NOFACES'):
        for f, mask, seq in A.get('F', []):
            if f == A.get('outer', 0): continue
            vs_ = [u for (_, u, _) in seq]
            if len(set(vs_)) != len(vs_): continue          # non-simple boundary walk: skip
            c = {}; const = Fr(0); okf = True
            def add(d, sc=Fr(1)):
                for x, a in d.items(): c[x] = c.get(x, 0) + sc * a
            L = len(seq)
            for t, (k, u, w) in enumerate(seq):
                ccw = (mask >> k) & 1
                if ccw:
                    add(same(k, u, w, Fr(1))); const += 2 if pos[(k, w)] < pos[(k, u)] else 0
                else:
                    add(same(k, w, u, Fr(1))); const += 2 if pos[(k, u)] < pos[(k, w)] else 0
                    const = const; 
                    # turning along a CW arc is minus its length
                    for x in list(same(k, w, u, Fr(1)).keys()): pass
                if not ccw:
                    # undo the + and apply -: we added +len; subtract 2*len
                    add(same(k, w, u, Fr(1)), Fr(-2)); const -= 2 * (2 if pos[(k, u)] < pos[(k, w)] else 0)
                kb, ub, wb = seq[(t + 1) % L]
                if ub != w: okf = False; break
                ccw_b = (mask >> kb) & 1
                g, lo_c, hi_c = gam[w]
                sg = Fr(1) if (k, kb) == (lo_c, hi_c) else Fr(-1)      # psi_kb(w) - psi_k(w) = sg*gam (mod 2)
                cc = Fr((1 - ccw_b) - (1 - ccw))
                glo, ghi = M.lb[g], M.ub[g]
                ilo, ihi = (sg * glo + cc, sg * ghi + cc) if sg > 0 else (sg * ghi + cc, sg * glo + cc)
                mm = math.floor((ilo + ihi) / 2 / 2 + Fr(1, 2))
                if ilo - 2 * mm < -1 or ihi - 2 * mm > 1: okf = False; break
                c[g] = c.get(g, 0) + sg; const += cc - 2 * mm
            if not okf: continue
            c = {x: a for x, a in c.items() if a != 0}
            M.fact(f'turning number of face {f}', [(c, Fr(2) - const, Fr(2) - const)])
    # hyperbolic triple / tetrahedron conditions on the inside-both crossing angles theta_ij (units pi)
    if not os.environ.get('NOHYP'):
        import itertools
        N = A['N']; masks = {mk for (_, mk, _) in A.get('F', [])}
        th = {}
        for (i, j), vs in pv.items():
            if len(vs) != 2: continue
            t = M.var(0, 1, name=f'th{i}{j}'); th[(i, j)] = t
            rows = [({t: Fr(1), M.EPS: Fr(-1)}, Fr(0), None), ({t: Fr(1), M.EPS: Fr(1)}, None, Fr(1))]
            for v in vs:
                g, lo_c, hi_c = gam[v]
                if M.ub[g] <= 1: rows.append(({t: Fr(1), g: Fr(1)}, Fr(1), Fr(1)))      # theta = 1 - gamma
                else: rows.append(({t: Fr(1), g: Fr(-1)}, Fr(-1), Fr(-1)))              # theta = gamma - 1
            M.fact(f'crossing angle of C{i},C{j}', rows)
        def T_(i, j): return th[(min(i, j), max(i, j))]
        def quad(i, j, si, sj):
            """quadrant angle at C_i x C_j in quadrant (si, sj) as (coef, const)"""
            return ({T_(i, j): Fr(1)}, Fr(0)) if si == sj else ({T_(i, j): Fr(-1)}, Fr(1))
        def proj(sub):
            return {tuple((mk >> k) & 1 for k in sub) for mk in masks}
        def sumq(pairs, sv):
            c = {}; k = Fr(0)
            for (x, y) in pairs:
                cc, kk = quad(x, y, sv[x], sv[y])
                for z, a in cc.items(): c[z] = c.get(z, 0) + a
                k += kk
            return c, k
        crossing = lambda i, j: (min(i, j), max(i, j)) in th
        krupp = {}
        for tri in itertools.combinations(range(N), 3):
            if not all(crossing(x, y) for x, y in itertools.combinations(tri, 2)): continue
            P = proj(tri); krupp[tri] = len(P) == 8
            pairs = list(itertools.combinations(tri, 2))
            if krupp[tri]:
                for bits in itertools.product((0, 1), repeat=3):
                    sv = dict(zip(tri, bits)); c, k = sumq(pairs, sv)
                    r = dict(c); r[M.EPS] = Fr(-1)
                    M.fact(f'Krupp triple {tri}: triangle {bits} angle sum > 1', [(r, Fr(1) - k, None)])
            else:
                miss = [b for b in itertools.product((0, 1), repeat=3) if b not in P]
                if len(miss) != 1: continue
                sv = dict(zip(tri, tuple(1 - b for b in miss[0]))); c, k = sumq(pairs, sv)
                r = dict(c); r[M.EPS] = Fr(1)
                M.fact(f'NonKrupp triple {tri}: triangle {tuple(1 - b for b in miss[0])} angle sum < 1', [(r, None, Fr(1) - k)])
        missv = {}
        for tri in itertools.combinations(range(N), 3):
            if tri in krupp and not krupp[tri]:
                P = proj(tri); mm = [b for b in itertools.product((0, 1), repeat=3) if b not in P]
                if len(mm) == 1: missv[tri] = mm[0]
        if os.environ.get('GTET', '1') == '1':
          for quadr in itertools.combinations(range(N), 4):
            tris = list(itertools.combinations(quadr, 3))
            if not all(t in krupp for t in tris): continue
            if all(krupp[t] for t in tris): continue          # compact case handled below
            P4 = proj(quadr)
            for bits in itertools.product((0, 1), repeat=4):
                if bits[0] == 1: continue
                sv = dict(zip(quadr, bits)); good = True
                for t in tris:                                  # hyperideal vertices: corner = link triangle
                    if krupp[t]: continue
                    if t not in missv: good = False; break
                    star = tuple(1 - b for b in missv[t]); r = tuple(sv[a] for a in t)
                    if r != star and r != tuple(1 - b for b in star): good = False; break
                if not good: continue
                for i, j in itertools.combinations(quadr, 2):   # every edge meets H^3
                    k, l = [x for x in quadr if x not in (i, j)]
                    vs = pv.get((i, j), [])
                    onedge = any(((S[(v, k)], S[(v, l)]) in ((sv[k], sv[l]), (1 - sv[k], 1 - sv[l]))) for v in vs)
                    inside = krupp[tuple(sorted((i, j, k)))] and krupp[tuple(sorted((i, j, l)))]
                    if not (onedge or inside): good = False; break
                if not good: continue
                i, j, k_, l = quadr
                for (a, b), (c_, d) in (((i, j), (k_, l)), ((i, k_), (j, l)), ((i, l), (j, k_))):
                    c, k = sumq([(a, c_), (a, d), (b, c_), (b, d)], sv)
                    r = dict(c); r[M.EPS] = Fr(1)
                    M.fact(f'hyperideal tetrahedron {quadr} sign {bits} matching {a}{b}|{c_}{d}: sum < 2', [(r, None, Fr(2) - k)])
        for quadr in itertools.combinations(range(N), 4):
            tris = list(itertools.combinations(quadr, 3))
            if not all(krupp.get(t, False) for t in tris): continue
            P = proj(quadr)
            miss = [b for b in itertools.product((0, 1), repeat=4) if b not in P]
            if len(miss) != 2: continue
            sv = dict(zip(quadr, miss[0]))
            i, j, k_, l = quadr
            for (a, b), (c_, d) in (((i, j), (k_, l)), ((i, k_), (j, l)), ((i, l), (j, k_))):
                c, k = sumq([(a, c_), (a, d), (b, c_), (b, d)], sv)
                r = dict(c); r[M.EPS] = Fr(1)
                M.fact(f'tetrahedron {quadr} matching {a}{b}|{c_}{d}: sum < 2', [(r, None, Fr(2) - k)])
    return M

def lp_solve(M, facts, lbs, ubs, relax_int=True, integral=False, tl=60):
    """solve max eps over the rows of the given facts with variable bounds lbs/ubs"""
    rows = [M.rows[r] for f in facts for r in M.facts[f][1]]
    cols = sorted({x for (c, _, _) in rows for x in c} | {M.EPS})
    ci = {x: t for t, x in enumerate(cols)}
    import highspy                                              # the LP solver; only for making certificates, the checkers do not come here
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('time_limit', float(tl))
    lp = highspy.HighsLp(); n = len(cols)
    lp.num_col_ = n; lp.num_row_ = len(rows)
    lp.col_cost_ = [(-1.0 if x == M.EPS else 0.0) for x in cols]
    lp.col_lower_ = [float(lbs[x]) for x in cols]; lp.col_upper_ = [float(ubs[x]) for x in cols]
    lp.row_lower_ = [(-INF if lo is None else float(lo)) for (_, lo, _) in rows]
    lp.row_upper_ = [(INF if hi is None else float(hi)) for (_, _, hi) in rows]
    colent = [[] for _ in range(n)]
    for ri, (c, _, _) in enumerate(rows):
        for x, a in c.items(): colent[ci[x]].append((ri, float(a)))
    st = [0]; idx = []; val = []
    for t in range(n):
        for ri, a in colent[t]: idx.append(ri); val.append(a)
        st.append(len(idx))
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = st; lp.a_matrix_.index_ = idx; lp.a_matrix_.value_ = val
    if integral:
        lp.integrality_ = [highspy.HighsVarType.kInteger if M.isint[x] else highspy.HighsVarType.kContinuous for x in cols]
    h.passModel(lp); h.run()
    return h, rows, cols

def milp_infeasible(M, facts, tl=60):
    h, rows, cols = lp_solve(M, facts, M.lb, M.ub, integral=True, tl=tl)
    s = h.modelStatusToString(h.getModelStatus())
    if s == 'Infeasible': return True
    if s != 'Optimal': return None
    return -h.getInfo().objective_function_value <= 1e-9

LAST_LAM = [None]; BEST_LAM = [None]

def certify_node(M, rows, cols, lbs, ubs, lam, cvec):
    """exact lower bound of cvec.x from multipliers lam (floats -> rationals)"""
    lamq = [Fr(l).limit_denominator(10**6) if abs(l) > 1e-12 else Fr(0) for l in lam]
    LAST_LAM[0] = lamq
    mu = {x: Fr(cvec.get(x, 0)) for x in cols}
    for l, (c, _, _) in zip(lamq, rows):
        if l == 0: continue
        for x, a in c.items(): mu[x] -= l * a
    LB = Fr(0)
    for l, (c, lo, hi) in zip(lamq, rows):
        if l == 0: continue
        if l > 0:
            if lo is None: return None
            LB += l * lo
        else:
            if hi is None: return None
            LB += l * hi
    for x in cols:
        m = mu[x]
        if m == 0: continue
        LB += m * (lbs[x] if m > 0 else ubs[x])
    return LB

def winding_range_ok(M, facts):
    """exact check: for every mod-row, all integers n that can satisfy it lie inside [-NBOUND, NBOUND]"""
    for f in facts:
        for r in M.facts[f][1]:
            c, lo, hi = M.rows[r]
            ns = [x for x in c if M.isint[x]]
            if not ns: continue
            n = ns[0]; cn = c[n]
            emin = sum(a * (M.lb[x] if a > 0 else M.ub[x]) for x, a in c.items() if x != n and x != M.EPS)
            emax = sum(a * (M.ub[x] if a > 0 else M.lb[x]) for x, a in c.items() if x != n and x != M.EPS)
            # rows: lo <= e + cn*n (+-eps) <= hi with cn = -2 and 0 <= eps; feasible n satisfy
            # e - 2n >= lo - eps_max  and  e - 2n <= hi + eps_max
            em = M.ub[M.EPS] if M.EPS in c else Fr(0)
            L = lo if lo is not None else None; H = hi if hi is not None else None
            if L is not None and (emax - (L - em)) / 2 > M.ub[n]: return False
            if H is not None and (emin - (H + em)) / 2 < M.lb[n]: return False
    return True

RECORD = []      # leaves of the last exact_bb run: (lo_overrides, hi_overrides, kind, multipliers)

def exact_bb(M, facts, maxnodes=200000):
    """returns number of nodes if every node is certified (eps <= 0 everywhere), else None"""
    RECORD.clear()
    h, rows, cols = lp_solve(M, facts, M.lb, M.ub)
    ci = {x: t for t, x in enumerate(cols)}
    import numpy as np
    stack = [({}, {})]; nodes = 0          # bound overrides: col -> Fr
    while stack:
        lo_o, hi_o = stack.pop(); nodes += 1
        if nodes > maxnodes: return None
        lbs = list(M.lb); ubs = list(M.ub)
        for x, v in lo_o.items(): lbs[x] = v
        for x, v in hi_o.items(): ubs[x] = v
        idx = np.array([ci[x] for x in cols if M.isint[x]], dtype=np.int32)
        h.changeColsBounds(len(idx), idx, np.array([float(lbs[cols[t]]) for t in idx]), np.array([float(ubs[cols[t]]) for t in idx]))
        h.run()
        s = h.modelStatusToString(h.getModelStatus())
        if s == 'Infeasible':
            _, ok, ray = h.getDualRay()
            if not ok: return None
            ray = list(ray); best = None
            for sg in (1, -1):
                LB = certify_node(M, rows, cols, lbs, ubs, [sg * r for r in ray], {})
                if LB is not None and LB > 0: best = LB; BEST_LAM[0] = LAST_LAM[0]
            if best is None: return None
            RECORD.append((dict(lo_o), dict(hi_o), 'ray', BEST_LAM[0]))
            continue
        if s != 'Optimal': return None
        eps = -h.getInfo().objective_function_value
        sol = h.getSolution()
        if eps <= 1e-9:
            lam = list(sol.row_dual); LB = None
            for sg in (1, -1):
                L = certify_node(M, rows, cols, lbs, ubs, [sg * l for l in lam], {M.EPS: -1})
                if L is not None and (LB is None or L > LB): LB = L; BEST_LAM[0] = LAST_LAM[0]
            if LB is not None and LB >= 0:
                RECORD.append((dict(lo_o), dict(hi_o), 'eps', BEST_LAM[0])); continue
        xv = list(sol.col_value); best = None
        for t, x in enumerate(cols):
            if not M.isint[x]: continue
            f = xv[t] - math.floor(xv[t])
            if 1e-7 < f < 1 - 1e-7:
                sc = min(f, 1 - f)
                if best is None or sc > best[0]: best = (sc, x, xv[t])
        if best is None:
            wide = [x for x in cols if M.isint[x] and ubs[x] > lbs[x]]
            if not wide: return None
            x = max(wide, key=lambda y: ubs[y] - lbs[y]); mid = (lbs[x] + ubs[x]) // 2
            h1 = dict(hi_o); h1[x] = Fr(mid); l2 = dict(lo_o); l2[x] = Fr(mid + 1)
            stack.append((lo_o, h1)); stack.append((l2, hi_o)); continue
        _, x, val = best
        fl = math.floor(val)
        h1 = dict(hi_o); h1[x] = Fr(fl); l2 = dict(lo_o); l2[x] = Fr(fl + 1)
        if h1[x] >= lbs[x]: stack.append((lo_o, h1))
        if l2[x] <= ubs[x]: stack.append((l2, hi_o))
    return nodes

def group_key(desc):
    """facts with the same key are added/removed together in the deletion filter"""
    if desc.startswith('v') and ' (via' in desc: return desc.split(' (via')[0]
    return desc

def core(M, tl=30):
    """deletion filter over groups of non-order facts (order facts always kept)"""
    order = [f for f, (d, _) in enumerate(M.facts) if d.startswith('order')]
    groups = {}
    for f, (d, _) in enumerate(M.facts):
        if not d.startswith('order'): groups.setdefault(group_key(d), []).append(f)
    cur = list(groups.values()); chunk = max(1, len(cur) // 4)
    flat = lambda gs: [f for g in gs for f in g]
    while True:
        i = 0
        while i < len(cur):
            trial = cur[:i] + cur[i + chunk:]
            if milp_infeasible(M, order + flat(trial), tl): cur = trial
            else: i += chunk
        if chunk == 1: break
        chunk = max(1, chunk // 2)
    single = flat(cur); i = 0
    if not os.environ.get('STAGE2'): return order, single
    while i < len(single):
        trial = single[:i] + single[i + 1:]
        if milp_infeasible(M, order + trial, tl): single = trial
        else: i += 1
    return order, single

def blocks():
    cur = None
    for ln in sys.stdin:
        p = ln.split()
        if p[0] == 'A': cur = {'id': int(p[1]), 'N': int(p[2]), 'V': int(p[3]), 'outer': int(p[4]) if len(p) > 4 else 0, 'nF': int(p[5]) if len(p) > 5 else 0, 'C': {}, 'X': {}, 'S': {}, 'T': {}, 'F': []}
        elif p[0] == 'C': cur['C'][int(p[1])] = [int(x) for x in p[2:]]
        elif p[0] == 'X': cur['X'][int(p[1])] = (int(p[2]), int(p[3]))
        elif p[0] == 'S': cur['S'][(int(p[1]), int(p[2]))] = int(p[3])
        elif p[0] == 'T': cur['T'][(int(p[1]), int(p[2]))] = int(p[4])
        elif p[0] == 'F':
            q = [int(x) for x in p[3:]]; cur['F'].append((int(p[1]), int(p[2]), [tuple(q[t:t + 3]) for t in range(0, len(q), 3)]))
        elif p[0] == 'E': yield cur

if __name__ == '__main__':
    os.makedirs('certs', exist_ok=True); os.makedirs('certs5', exist_ok=True)
    for A in blocks():
        M = build(A)
        allf = list(range(len(M.facts)))
        if not winding_range_ok(M, allf):
            print(A['id'], 'NOCERT', 'winding-range', flush=True); continue
        r = milp_infeasible(M, allf, 120)
        if not r:
            print(A['id'], 'NOCERT', 'milp-feasible' if r is False else 'milp-timeout', flush=True); continue
        import time; t0 = time.time()
        order, cur = core(M); t1 = time.time()
        nodes = exact_bb(M, order + cur)
        if nodes is None:
            nodes = exact_bb(M, allf)
            used = allf if nodes is not None else None
        else: used = order + cur
        if nodes is None:
            print(A['id'], 'NOCERT', 'exact-bb-failed', len(cur), flush=True); continue
        import json
        # rows order used by lp_solve: rows of the facts in 'used' order
        with open((f'certs/{A["id"]}.json' if A['N'] == 6 else f'certs{A["N"]}/{A["id"]}.json'), 'w') as f:
            json.dump({'id': A['id'], 'facts': [M.facts[fi][0] for fi in used],
                       'leaves': [{'lo': {M.name[x] + '#' + str(x): str(v) for x, v in lo.items()},
                                   'hi': {M.name[x] + '#' + str(x): str(v) for x, v in hi.items()},
                                   'kind': kind, 'lam': [str(l) for l in lam]} for lo, hi, kind, lam in RECORD]}, f)
        with open((f'certs/{A["id"]}.txt' if A['N'] == 6 else f'certs{A["N"]}/{A["id"]}.txt'), 'w') as f:
            f.write(f'# arrangement {A["id"]}: {len(cur)} non-order facts, exact B&B nodes {nodes}\n')
            for fi in used:
                if not M.facts[fi][0].startswith('order'): f.write(M.facts[fi][0] + '\n')
        print(A['id'], 'CERT', len(cur), nodes, f'core {t1-t0:.0f}s bb {time.time()-t1:.0f}s', flush=True)
