"""reality.py WIT_LINES OUT.jsonl [ngauge]  -- put real drawings into the frame and test my case list and my rows.
For each stored drawing (line "index x y r x6" of data/wit_6.txt):
  1. map of the drawing (geom.py, rigorous) and an isomorphism onto the map of code[index] (drawing.py);
  2. the chosen discs of the code (side without face 0) on the drawing -> signs tau of the circles;
  3. Lorentz/paraboloid model: point (x,y) -> (x, y, x^2+y^2, 1), Q(u) = u1^2 + u2^2 - u3 u4, circle c -> H_c = (-2x_c, -2y_c, 1, |c|^2 - r^2);
  4. for the identity gauge and ngauge-1 random gauges: the normal form of Section 10.1 (exact), the chamber, the gaps, tau (tau_0 = +1
     by the choice of the future nappe), the future triple points -> the case of the drawing; the same with H_5 replaced by -H_5;
  5. checks: (a) the case is in my enumeration (frame.cases, both orientation rules), (b) every row of my case holds at the drawing
     (exactly; the lens parameter lam = -Q(P,R)/Q(R,R)), (c) the orientation rules hold for the real determinants,
     (d) the key of the drawing is the key of the case.
Writes one record per (drawing, gauge) for repo_reality.py (the same test for the repository's enumeration)."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
OUT = SIX + '/check/work/tests/qlp'; _os.makedirs(OUT, exist_ok=True)
import sys, json, random, itertools
from fractions import Fraction
import arr, frame, drawing
from frame import det4, sgn, tri, cof

DATA = SIX + '/check/work/data'
CODES = arr.load_codes(f'{DATA}/arr_6.txt')

QD = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, Fraction(-1, 2)], [0, 0, Fraction(-1, 2), 0]]


def mat_inv(M):
    n = len(M); A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]


def matmul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def transpose(A): return [list(r) for r in zip(*A)]
def bil(Q, u, v): return sum(u[a] * Q[a][b] * v[b] for a in range(4) for b in range(4))


def solve_comb(rows, h):
    """coefficients c with h = sum c_m rows[m] (4 independent rows)"""
    Mi = mat_inv(transpose(rows))                        # columns = rows
    return [sum(Mi[a][b] * h[b] for b in range(4)) for a in range(4)]


def setup(line):
    f = line.split(); idx = int(f[0])
    circ, icirc = drawing.circles_exact(f[1:])
    D = drawing.DMap(icirc)
    A = arr.Arr(CODES[idx])
    iso = drawing.isomorphism(D, A)
    if iso is None: raise ValueError('no isomorphism')
    phi, o = iso
    lab = {}                                             # drawing circle -> code curve
    for x in range(4 * D.V): lab.setdefault(D.circ_of_dart[x], A.cid[phi[x]])
    assert sorted(lab.values()) == list(range(6))
    sides = drawing.geom.sides(icirc)                    # (i,j) -> [point where i enters j, point where i leaves j], k -> -1 inside / +1 outside
    inv_phi = [0] * (4 * D.V)
    for x, y in enumerate(phi): inv_phi[y] = x
    interior = {}                                        # code curve k -> is the chosen disc of k the interior of its circle?
    for v in range(A.V):
        u = inv_phi[4 * v] >> 2; i, j, tt = D.vkey[u]; row = sides[(i, j)][0 if tt == 'E' else 1]
        for c, k in lab.items():
            if c in (i, j): continue
            val = (A.vside[v][k] == 1) == (row[c] == -1)
            if interior.setdefault(k, val) != val: raise ValueError('inconsistent discs')
    if len(interior) < 6: raise ValueError('a curve without a vertex off it')
    circ_of = {k: c for c, k in lab.items()}
    H = {}; tau = {}
    for k in range(6):
        x, y, r = circ[circ_of[k]]
        H[k] = [-2 * x, -2 * y, Fraction(1), x * x + y * y - r * r]
        tau[k] = -1 if interior[k] else 1                # H < 0 inside the circle
    return idx, A, H, tau, o


def drawing_case(A, H, tau, p):
    """the case of the drawing in gauge p (circle k -> plane p[k]); returns a dict, or None if 0,a,b,c,d are not distinct"""
    Hp = [None] * 6; tp = [None] * 6
    for k in range(6): Hp[p[k]] = H[k]; tp[p[k]] = tau[k]
    c = solve_comb(Hp[:4], Hp[4])
    if any(x == 0 for x in c): return None
    F = [[c[m] * x for x in Hp[m]] for m in range(4)] + [Hp[4], Hp[5]]
    tau2 = [tp[m] * sgn(c[m]) for m in range(4)] + [tp[4], tp[5]]
    M = F[:4]; Mi = mat_inv(M)                           # y = M x
    e = solve_comb(F[:4], F[5])                          # F_5 = sum e_m F_m  ->  (a,b,c,d) = e in y-coordinates
    vals = [Fraction(0)] + e
    if len(set(vals)) < 5: return None
    flip = tau2[0] == -1
    if flip: tau2 = [-t for t in tau2]
    Qy = matmul(matmul(transpose(Mi), QD), Mi)          # Q in y-coordinates
    p0 = [sum(M[a][b] * v for b, v in enumerate([0, 0, 0, 1])) for a in range(4)]   # future null vector (origin of the plane) in y
    def future(u):                                       # u timelike: in the future nappe (after the choice tau_0 = +1)
        f = bil(Qy, u, p0) < 0
        return f != flip
    out = []
    for neg5 in (False, True):
        ee = [-x for x in e] if neg5 else e; tt = list(tau2)
        if neg5: tt[5] = -tt[5]
        vv = [Fraction(0)] + ee
        order = tuple(sorted(range(5), key=lambda s: vv[s]))
        g = [vv[order[t + 1]] - vv[order[t]] for t in range(4)]
        Hf = frame.planes(order, g); assert Hf[5] == ee and Hf[4] == [1, 1, 1, 1]
        X = {t: cof(Hf[t[0]], Hf[t[1]], Hf[t[2]]) for t in frame.TRIS}
        ins = {}
        for t in frame.TRIS:
            q = bil(Qy, X[t], X[t])
            assert q != 0
            if q < 0: ins[t] = 1 if future(X[t]) else -1
        out.append({'order': order, 'tau': tuple(tt), 'g': g, 'H': Hf, 'X': X, 'Q': Qy, 'inside': ins, 'future': future, 'neg5': neg5})
    return out


def check_rows(rows, dc):
    """all rows s Q(u,w) > 0 at the drawing; lens parameters computed from the drawing.  returns list of failures"""
    Q, X = dc['Q'], dc['X']; lam = {}; bad = []
    for s, u, w in rows:
        for v in (u, w):
            if any(t[0] == 'lam' for t in v):
                ij = tuple(sorted(set(v[0][1]) & set(v[1][1])))
                if ij not in lam:
                    P = next(t for t in v if t[0] != 'lam'); R = next(t for t in v if t[0] == 'lam')
                    Pv = [Fraction(P[0]) * P[2] * x for x in X[P[1]]]; Rv = [R[2] * x for x in X[R[1]]]
                    lam[ij] = -bil(Q, Pv, Rv) / bil(Q, Rv, Rv)
                    if lam[ij] <= 0: bad.append(('lam<=0', ij))
                    y = [a + lam[ij] * b for a, b in zip(Pv, Rv)]
                    if not (bil(Q, y, y) < 0 and dc['future'](y)): bad.append(('lens point not future inside', ij))
    def val(v):
        r = [Fraction(0)] * 4
        for t in v:
            coef = (lam[tuple(sorted(set(v[0][1]) & set(v[1][1])))] * t[2]) if t[0] == 'lam' else Fraction(t[0]) * t[2]
            for a in range(4): r[a] += coef * X[t[1]][a]
        return r
    for s, u, w in rows:
        if not s * bil(Q, val(u), val(w)) > 0: bad.append(('row', s, u, w))
    return bad


def orient_real(A, p, dc, trip):
    vals = set()
    for c, x, y, z, a in trip:
        d = det4([dc['H'][c], dc['H'][x], dc['H'][y], dc['H'][z]])
        vals.add(a * dc['tau'][c] * dc['tau'][x] * dc['tau'][y] * dc['tau'][z] * sgn(d))
    return vals


def real_key(dc, p):
    out = []
    for S in frame.SUB4:
        d = det4([dc['H'][p[x]] for x in S]); s = sgn(d)
        for x in S: s *= dc['tau'][p[x]]
        out.append(s)
    return tuple(x * out[0] for x in out)


def main():
    lines = [ln for ln in open(sys.argv[1]) if ln.strip()]
    ng = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    rng = random.Random(7)
    stat = {'drawings': 0, 'skipped': 0, 'gauges': 0, 'degenerate_gauge': 0, 'descriptions': 0, 'in_my_list': 0, 'not_in_my_list': 0,
            'rows_checked': 0, 'row_failures': 0, 'orient_fail': 0, 'key_fail': 0, 'triples': 0}
    skips = {}
    with open(sys.argv[2], 'w') as out:
        for ln in lines:
            try: idx, A, H, tau, o = setup(ln)
            except Exception as ex:
                stat['skipped'] += 1; skips[str(ex)[:40]] = skips.get(str(ex)[:40], 0) + 1; continue
            stat['drawings'] += 1
            gauges = [list(range(6))]
            while len(gauges) < ng:
                q = list(range(6)); rng.shuffle(q)
                if q not in gauges: gauges.append(q)
            for p in gauges:
                dcs = drawing_case(A, H, tau, p)
                if dcs is None: stat['degenerate_gauge'] += 1; continue
                stat['gauges'] += 1
                R1, R2 = frame.triples_for(A, p); stat['triples'] += len(R1) + len(R2)
                mine = {}
                for c in frame.cases(A, p, chi=2): mine[(c['order'], c['tau'], frozenset(c['inside'].items()))] = c
                for dc in dcs:
                    stat['descriptions'] += 1
                    k = (dc['order'], dc['tau'], frozenset(dc['inside'].items()))
                    rec = {'id': idx, 'perm': p, 'order': list(dc['order']), 'tau': list(dc['tau']), 'neg5': dc['neg5'],
                           'inside': [[list(t), s] for t, s in sorted(dc['inside'].items())], 'g': [str(x) for x in dc['g']],
                           'Q': [[str(x) for x in r] for r in dc['Q']], 'orient_o': o}
                    ov = orient_real(A, p, dc, R1 + R2)
                    if len(ov) > 1: stat['orient_fail'] += 1; rec['orient_fail'] = True
                    if real_key(dc, p) != frame.key(dc['order'], dc['tau'], p): stat['key_fail'] += 1; rec['key_fail'] = True
                    if k in mine:
                        stat['in_my_list'] += 1
                        rows = frame.rows_of(mine[k]); bad = check_rows(rows, dc)
                        stat['rows_checked'] += len(rows); stat['row_failures'] += len(bad)
                        rec['my_rows'] = len(rows); rec['my_bad'] = [str(b)[:200] for b in bad[:3]]
                    else:
                        stat['not_in_my_list'] += 1; rec['not_in_my_list'] = True
                    out.write(json.dumps(rec) + '\n')
            if stat['drawings'] % 100 == 0: print(stat, flush=True)
    print('FINAL', stat, 'skips', skips, flush=True)


if __name__ == '__main__':
    main()
