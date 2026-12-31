"""Independent check of the 21 'hyp' certificates (section 9 of the paper), and a numerical test of my reading of the lemmas on real drawings.
Rows for a circle c (variables d_ij = distance of the geodesics of i and j in the disc of c, r_i = log tan(alpha_ic / 2)):
  offset: i, j cross c with non-interleaved ends.  a = -e_ij r_i, b = -e_ji r_j, e_ij = +1 if the ends of j lie in D_i, else -1.
          i, j cross inside D_c: -d + a + b > 0;  outside: -d - a - b > 0;  do not cross: d - a - b > 0 and d + a + b > 0.
  four a: y separates x and z: d_xz - d_xy - d_yz >= 0.     four b: 1,2,3,4 in convex position: d_13 + d_24 - d_12 - d_34 >= 0, d_13 + d_24 - d_23 - d_14 >= 0.
  d_ij >= 0."""
import sys, os, math, itertools, random
from fractions import Fraction as Fr

def rows_for(seq, in_ci, cross_side):
    """seq: cyclic list of the other circles at the vertices of c.  Returns dict: frozenset of (var, coef) -> strict?"""
    pos = {}
    for k, j in enumerate(seq): pos.setdefault(j, []).append(k)
    chords = [j for j in pos if len(pos[j]) == 2]
    def between(j, i):      # number of ends of j strictly between the two ends of i
        a, b = pos[i]; return sum(1 for p in pos[j] if a < p < b)
    def inter(i, j): return between(j, i) == 1
    R = {}
    def put(terms, strict):
        d = {}
        for v, co in terms: d[v] = d.get(v, 0) + co
        R[frozenset((v, co) for v, co in d.items() if co)] = strict
    dv = lambda i, j: ('d', min(i, j), max(i, j))
    for i, j in itertools.combinations(chords, 2):
        if inter(i, j): continue
        a = [(('r', i), -1 if in_ci[(j, i)] else 1)]; b = [(('r', j), -1 if in_ci[(i, j)] else 1)]
        u = a + b; mu = [(v, -co) for v, co in u]
        cs = cross_side.get((min(i, j), max(i, j)))
        if cs == 'in': put([(dv(i, j), -1)] + u, True)
        elif cs == 'out': put([(dv(i, j), -1)] + mu, True)
        elif cs is None: put([(dv(i, j), 1)] + mu, True); put([(dv(i, j), 1)] + u, True)
        put([(dv(i, j), 1)], False)
    def sep(y, x, z):       # y separates x from z
        return (between(x, y) == 2) != (between(z, y) == 2)
    for x, y, z in itertools.permutations(chords, 3):
        if x < z and not inter(x, y) and not inter(y, z) and not inter(x, z) and sep(y, x, z):
            put([(dv(x, z), 1), (dv(x, y), -1), (dv(y, z), -1)], False)
    for q in itertools.combinations(chords, 4):
        if any(inter(i, j) for i, j in itertools.combinations(q, 2)): continue
        if any(sep(y, x, z) for y in q for x, z in itertools.combinations([w for w in q if w != y], 2)): continue
        order = sorted(q, key=lambda j: pos[j][0])      # convex position: the cyclic order is the order of the first ends
        g1, g2, g3, g4 = order
        put([(dv(g1, g3), 1), (dv(g2, g4), 1), (dv(g1, g2), -1), (dv(g3, g4), -1)], False)
        put([(dv(g1, g3), 1), (dv(g2, g4), 1), (dv(g2, g3), -1), (dv(g1, g4), -1)], False)
    return R

# ---------- maps from codes (my own small reader) ----------
def read_map(code):
    V = len(code) // 8; e = [4 * (ord(code[2 * d]) - 48) + (ord(code[2 * d + 1]) - 48) for d in range(4 * V)]
    cid = [-1] * (4 * V); n = 0; fwd = [0] * (4 * V)
    for d in range(4 * V):
        if cid[d] < 0:
            x = d
            while True:
                y = e[x]; cid[x] = n; cid[y] = n; fwd[x] = 1; x = y ^ 2
                if x == d: break
            n += 1
    fid = [-1] * (4 * V); F = 0; fd = []
    for d in range(4 * V):
        if fid[d] < 0:
            x = d; lst = []
            while True:
                fid[x] = F; lst.append(x); y = e[x]; x = (y & ~3) | ((y + 3) & 3)
                if x == d: break
            fd.append(lst); F += 1
    side = [-1] * F; side[0] = 0; st = [0]
    while st:
        f = st.pop()
        for x in fd[f]:
            g = fid[e[x]]; s = side[f] ^ (1 << cid[x])
            if side[g] < 0: side[g] = s; st.append(g)
            else: assert side[g] == s
    return V, e, cid, fwd, fid, side, n

def map_rows(code, c, sigma):
    V, e, cid, fwd, fid, side, n = read_map(code)
    vbit = [side[fid[4 * v]] for v in range(V)]
    d0 = next(d for d in range(4 * V) if cid[d] == c and fwd[d]); seq = []; verts = []; x = d0
    while True:
        v = x >> 2; other = cid[(x & ~3) | ((x + 1) & 3)]; seq.append(other); verts.append(v); x = e[x] ^ 2
        if x == d0: break
    inside = lambda v, k: ((vbit[v] >> k) & 1) == sigma[k]
    in_ci = {}
    for j in set(seq):
        vj = [verts[k] for k in range(len(seq)) if seq[k] == j]
        for i in set(seq):
            if i == j: continue
            s = {inside(v, i) for v in vj}
            if len(s) == 1: in_ci[(j, i)] = s.pop()
    cross_side = {}
    for v in range(V):
        a, b = sorted((cid[4 * v], cid[4 * v + 1]))
        if c in (a, b): continue
        cross_side.setdefault((a, b), set()).add(inside(v, c))
    cs = {k: ('in' if s == {True} else 'out' if s == {False} else 'mixed') for k, s in cross_side.items()}
    return rows_for(seq, in_ci, cs)

def check_certs(fn, arrfile):
    codes = open(arrfile).read().split('\n'); certs = []; cur = None
    for l in open(fn):
        f = l.split()
        if not f: continue
        if f[0] == 'H': cur = (int(f[1]), []); certs.append(cur)
        elif f[0] == 'E': cur = None
        else:
            terms = []
            for t in f[2:]:
                co, v = t.split(':'); p = v.split(',')
                terms.append(((p[0], int(p[1]), int(p[2]), int(p[3])) if p[0] == 'd' else (p[0], int(p[1]), int(p[2])), int(co)))
            cur[1].append((Fr(f[0]), int(f[1]), terms))
    ok = 0
    for idx, lines in certs:
        cs = {v[1] for _, _, terms in lines for v, co in terms if v[0] == 'd'}; assert len(cs) == 1; c = cs.pop()
        # the sum must vanish identically, the multipliers must be positive and a strict line must be present
        tot = {}
        for m, strict, terms in lines:
            assert m > 0
            for v, co in terms: tot[v] = tot.get(v, 0) + m * co
        zero = all(x == 0 for x in tot.values()); has_strict = any(strict for _, strict, _ in lines)
        good = None
        for sig in itertools.product((0, 1), repeat=6):
            R = map_rows(codes[idx], c, sig); allv = True
            for m, strict, terms in lines:
                key = []
                for v, co in terms:
                    if v[0] == 'd': key.append((('d', v[2], v[3]), co))
                    else: key.append((('r', v[1] if v[2] == c else v[2]), co))
                k = frozenset(key)
                if k not in R or (strict and not R[k]): allv = False; break
            if allv: good = sig; break
        res = zero and has_strict and good is not None
        ok += res
        print(idx, 'circle', c, 'lines', len(lines), 'sum zero:', zero, 'strict line:', has_strict, 'sides for which every line is a valid row:', good, '->', 'VERIFIED' if res else 'NOT VERIFIED')
    print(ok, 'of', len(certs), 'certificates verified by my own derivation of the rows')

# ---------- numerical test on real drawings ----------
def numeric_test(nsamp, seed, seqfile):
    """the rows at real drawings;  seqfile: the file seq_6.txt that the step 'drawings' writes"""
    sys.path.insert(0, os.path.abspath(__file__).rsplit('/check/second/', 1)[0] + '/check/second/drawings'); import run_geom
    random.seed(seed); samp = random.sample(open(seqfile).readlines(), nsamp); table = run_geom.table(6)
    nrow = 0; worst = 1e9; bad = 0
    for l in samp:
        idx, n, src, name, seq = l.rstrip('\n').split(';'); ln = src.split(':')[1]; v = [float(x) for x in table[int(ln)].split()[1:]]; circ = [(v[3 * i], v[3 * i + 1], v[3 * i + 2]) for i in range(6)]
        toks = [[(int(t[0]), t[1]) for t in c.split()] for c in seq.split('|')]
        def pt(i, j, typ):          # crossing of i and j where i enters (E) or leaves (L) j, as complex
            (xi, yi, ri), (xj, yj, rj) = circ[i], circ[j]; dx, dy = xj - xi, yj - yi; d = math.hypot(dx, dy)
            base = math.atan2(dy, dx); phi = math.acos(max(-1, min(1, (d * d + ri * ri - rj * rj) / (2 * d * ri))))
            a = base - phi if typ == 'E' else base + phi
            return complex(xi + ri * math.cos(a), yi + ri * math.sin(a))
        def inside(p, k): return abs(p - complex(circ[k][0], circ[k][1])) < circ[k][2]
        def theta(i, j):
            (xi, yi, ri), (xj, yj, rj) = circ[i], circ[j]; d2 = (xi - xj) ** 2 + (yi - yj) ** 2
            return math.pi - math.acos(max(-1.0, min(1.0, (ri * ri + rj * rj - d2) / (2 * ri * rj))))
        for c in range(6):
            seqc = [j for j, t in toks[c]]; P = {}
            for j, t in toks[c]: P.setdefault(j, []).append(pt(c, j, t))
            in_ci = {}
            for j in P:
                for i in P:
                    if i != j:
                        s = {inside(p, i) for p in P[j]}
                        if len(s) == 1: in_ci[(j, i)] = s.pop()
            cs = {}
            for i, j in itertools.combinations(sorted(P), 2):
                if any(tj == i for tj, _ in toks[j]):
                    s = {inside(pt(i, j, 'E'), c), inside(pt(i, j, 'L'), c)}
                    cs[(i, j)] = 'in' if s == {True} else 'out' if s == {False} else 'mixed'
            R = rows_for(seqc, in_ci, cs)
            val = {}
            for i in P: val[('r', i)] = math.log(math.tan(theta(i, c) / 2))
            for i, j in itertools.combinations(sorted(P), 2):
                a1, a2 = P[i]; b1, b2 = P[j]; cr = ((a1 - b1) * (a2 - b2) / ((a1 - b2) * (a2 - b1))).real
                if cr <= 0: continue        # interleaved
                if cr > 1: cr = 1 / cr
                val[('d', i, j)] = math.acosh((1 + cr) / (1 - cr)) if cr < 1 else float('inf')
            for key, strict in R.items():
                if any(v not in val for v, co in key): bad += 1; continue
                s = sum(co * val[v] for v, co in key); nrow += 1; worst = min(worst, s)
                if s < -1e-7: bad += 1
    print('numerical test:', nsamp, 'drawings,', nrow, 'rows, smallest value', worst, ' violations', bad)

if __name__ == '__main__':
    SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]
    if sys.argv[1] == 'num': numeric_test(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    else: check_certs(sys.argv[2] if len(sys.argv) > 2 else f'{SIX}/proofs/hyp/hyp_cert_6.txt', f'{SIX}/check/work/data/arr_6.txt')
