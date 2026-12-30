"""mycheck.py -- my own checker for the linear certificates of Section 10.4 (certs/qlp/<id>.json.gz).

What is taken from the repository: only the transcription of its row descriptors (repo_dump.py), needed to know which inequality a
row index m of the certificate means.  Every descriptor that a certificate uses is checked against MY derivation of the case
(frame.py, written from the paper), so the transcription is not trusted.  All the rest is mine:
  (1) completeness: every case of my enumeration (frame.cases, with the orientation rules the file declares: chi 0 none, 1 R1, 2 R1+R2)
      is a case of the file; cases are matched by (chamber, tau, future triple points read off the descriptors of the file's case);
  (2) validity: every row used is one of the inequalities of Lemma 10.1 for that case (rules a-f in valid_row);
  (3) identity: sum c * mu * s_m * Q(u_m, w_m) = 0 identically in the 10 coefficients of Q, in g' and in the lens parameters, computed
      with python-flint polynomials from my own frame (H_5 = planes(order, M g'));  c > 0, at least one term;
  (4) cover: the cones are the leaves of a tree of bisections of the chamber (any longest edge may be bisected; checked from scratch),
      and their normalised volumes add up to 1.
usage: mycheck.py DUMP.jsonl [ids..]   (DUMP: repo_dump.py output for the identity gauge of the qlp members)"""
import sys, os, json, gzip, itertools
from fractions import Fraction
from math import gcd
import flint
import arr, frame

ROOT = '/tmp/six-circles'
CODES = arr.load_codes(f'{ROOT}/six-circle-arrangements/data/arr_6.txt')
CERTDIR = os.environ.get('CERTDIR', f'{ROOT}/six-circle-arrangements/certs/qlp')
IDX = [(a, b) for a in range(4) for b in range(a, 4)]


class Bad(Exception): pass


# ---------------- validity of a row descriptor for my case ----------------

def parse_vec(v):
    return tuple((int(li) if not isinstance(li, list) else None, tuple(t), Fraction(s)) for li, t, s in v)


def common_pair(t1, t2):
    c = tuple(sorted(set(t1) & set(t2)))
    return c if len(c) == 2 else None


class Validator:
    def __init__(self, case):
        self.c = case; self.lam = {}                       # lambda index -> (pair, tri carrying lambda)
        non = set(case['noncross'])
        self.out_all = set(case['outside']) | {t for t in frame.TRIS if any(p in non for p in itertools.combinations(t, 2))}
        self.non = non

    def kind(self, v):
        if any(li is None for li, t, s in v): raise Bad('vector with a polynomial coefficient')
        if len(v) == 1:
            li, t, s = v[0]
            if li != -1 or abs(s) != 1: raise Bad('single term with parameter or weight')
            return ('T', t, int(s))
        if len(v) == 2:
            (l1, t1, s1), (l2, t2, s2) = v
            if l1 == -1 and l2 == -1:
                if s1 == 0 or s2 == 0 or t1 == t2: raise Bad('degenerate combination')
                return ('N', t1, t2)
            if (l1 == -1) == (l2 == -1): raise Bad('two parameters')
            (lp, tp, sp), (lr, tr, sr) = (v[0], v[1]) if l1 == -1 else (v[1], v[0])
            if abs(sp) != 1 or abs(sr) != 1: raise Bad('lens vector with weight')
            pr = common_pair(tp, tr)
            if pr is None: raise Bad('lens vector not on one line')
            old = self.lam.setdefault(lr, (pr, tr))
            if old != (pr, tr): raise Bad('one parameter used for two lens vectors')
            return ('L', pr, ((tp, int(sp)), (tr, int(sr))))
        raise Bad('vector with %d terms' % len(v))

    def time(self, k):
        """+1 future, -1 past, 0 neither"""
        if k[0] == 'T':
            s = self.c['inside'].get(k[1])
            return 0 if s is None else (1 if k[2] == s else -1)
        if k[0] == 'L':
            P, R = self.c['lens'].get(k[1], (None, None))
            if P is None: return 0
            got = set(k[2])
            if got == {P, R}: return 1
            if got == {(P[0], -P[1]), (R[0], -R[1])}: return -1
            return 0
        return 0

    def check(self, s, u, w):
        ku, kw = self.kind(u), self.kind(w)
        if s not in (1, -1): raise Bad('row without strict sign')
        if u == w:
            if ku[0] == 'T':
                if s == -1 and ku[1] in self.c['inside']: return 'a'
                if s == 1 and ku[1] in self.out_all: return 'b'
                raise Bad('Q(X,X) row with wrong sign for %s' % (ku[1],))
            if ku[0] == 'L':
                if s == -1 and self.time(ku) != 0: return 'c'
                raise Bad('lens vector row not valid')
            if ku[0] == 'N':
                pr = common_pair(ku[1], ku[2])
                if s == 1 and pr is not None and pr in self.non: return 'd'
                raise Bad('combination row not on a non-crossing line')
        if s == -1:
            tu, tw_ = self.time(ku), self.time(kw)
            if tu != 0 and tu == tw_: return 'e'
            if ku[0] == 'T' and kw[0] == 'T':
                for P, R in self.c['lens'].values():
                    got = {(ku[1], ku[2]), (kw[1], kw[2])}
                    if got == {P, R} or got == {(P[0], -P[1]), (R[0], -R[1])}: return 'f'
        raise Bad('row not derivable: %s %s %s' % (s, ku, kw))


# ---------------- exact identity ----------------

class Ring:
    def __init__(self, nlam):
        self.names = tuple(f'g{i}' for i in range(4)) + tuple(f'l{i}' for i in range(nlam))
        self.ctx = flint.fmpq_mpoly_ctx.get(self.names, 'lex'); self.gens = self.ctx.gens(); self.nv = len(self.names)

    def mono(self, mu):
        e = [0] * self.nv
        for v, k in mu:
            if not (0 <= v < self.nv) or k < 1: raise Bad('bad multiplier monomial')
            e[v] += k
        return self.ctx.term(exp_vec=tuple(e), coeff=flint.fmpq(1))


def frame_X(order, M, R):
    """my triple points as polynomials in g' (g = M g')"""
    gp = R.gens[:4]
    g = [sum((M[i][j] * gp[j] for j in range(4) if M[i][j]), R.ctx.from_dict({})) for i in range(4)]
    H = frame.planes(order, g)
    H = [[(x if not isinstance(x, int) else R.ctx.from_dict({(0,) * R.nv: x}) if x else R.ctx.from_dict({})) for x in row] for row in H]
    return {t: frame.cof(H[t[0]], H[t[1]], H[t[2]]) for t in frame.TRIS}


def vec_poly(v, X, R):
    out = [R.ctx.from_dict({}) for _ in range(4)]
    for li, t, s in v:
        c = R.ctx.from_dict({(0,) * R.nv: flint.fmpq(s.numerator, s.denominator)})
        if li != -1: c = c * R.gens[4 + li]
        for a in range(4): out[a] = out[a] + c * X[t][a]
    return out


def row_slots(u, w, X, R):
    x, y = vec_poly(u, X, R), vec_poly(w, X, R)
    return [x[a] * y[b] + x[b] * y[a] if a != b else x[a] * y[a] for a, b in IDX]


# ---------------- cover ----------------

def bisections(M):
    cols = [[M[i][j] for i in range(4)] for j in range(4)]; sums = [sum(c) for c in cols]
    if any(s <= 0 for s in sums): return []
    L = {}
    for a, b in itertools.combinations(range(4), 2):
        L[(a, b)] = sum((Fraction(x, sums[a]) - Fraction(y, sums[b])) ** 2 for x, y in zip(cols[a], cols[b]))
    mx = max(L.values()); cand = [e for e in L if L[e] == mx]
    unit = [j for j in range(4) if sum(1 for x in cols[j] if x) == 1]          # the variant 'vsplit': longest edge not at a chamber vertex
    if len(unit) == 1:
        L2 = {e: l for e, l in L.items() if unit[0] not in e}
        if L2: m2 = max(L2.values()); cand += [e for e in L2 if L2[e] == m2 and e not in cand]
    out = []
    for a, b in cand:
        mid = [x * sums[b] + y * sums[a] for x, y in zip(cols[a], cols[b])]; gg = 0
        for x in mid: gg = gcd(gg, x)
        mid = [x // gg for x in mid]
        ch = []
        for r in (a, b):
            c2 = [list(c) for c in cols]; c2[r] = mid; ch.append(tuple(tuple(c2[j][i] for j in range(4)) for i in range(4)))
        out.append(ch)
    return out


def det4(M): return frame.det4([list(r) for r in M])


def inside_cone(L, M):
    """every column of L is a non-negative combination of the columns of M (exact)"""
    Mi = mat_inv4(M)
    for j in range(4):
        col = [L[i][j] for i in range(4)]
        if any(sum(Mi[a][b] * col[b] for b in range(4)) < 0 for a in range(4)): return False
    return True


def mat_inv4(M):
    n = 4; A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]


def covered(M, leaves, used, depth=0, memo=None):
    """M is the union of leaves of a bisection tree below M (any longest edge may be bisected).  Pruning: the leaves inside M must have
    at least the volume of M (necessary, since a tree's leaves inside M tile it)."""
    if memo is None: memo = {}
    if M in leaves: used.add(M); return True
    if depth > 40: return False
    if M in memo: return memo[M]
    if sum((volume(L) for L in leaves if inside_cone(L, M)), Fraction(0)) < volume(M): memo[M] = False; return False
    for ch in bisections(M):
        u2 = set()
        if all(covered(c, leaves, u2, depth + 1, memo) for c in ch):
            used |= u2; memo[M] = True; return True
    memo[M] = False
    return False


def volume(M):
    cs = [sum(M[i][j] for i in range(4)) for j in range(4)]; p = 1
    for x in cs: p *= x
    return Fraction(abs(det4(M)), p)


# ---------------- one certificate ----------------

def check(i, dumprec, mixed_ok=True):
    with gzip.open(f'{CERTDIR}/{i}.json.gz', 'rt') as f: C = json.load(f)
    if C.get('id') != i: raise Bad('id')
    chi = int(C.get('chi', 0))
    if chi not in (0, 1, 2): raise Bad('chi flag')
    A = arr.Arr(CODES[i])
    mine = list(frame.cases(A, chi=chi))
    have = {(tuple(D['order']), tuple(D['tau'])) for D in C['cases']}
    for c in mine:                                          # early refusal, before the transcription is needed
        if (c['order'], c['tau']) not in have: raise Bad('my case %s %s is not certified in the file' % (c['order'], c['tau']))
    if dumprec is None: raise Bad('no transcription of the row descriptors for this arrangement')
    rc = {(tuple(c['order']), tuple(c['tau']), tuple(c['bits'])): c for c in dumprec['cases']}
    file_cases = {}
    for D in C['cases']:
        k = (tuple(D['order']), tuple(D['tau']), tuple(D['bits']))
        if k not in rc: raise Bad('a case of the file is not a case of the transcription')
        R = rc[k]
        if len(R['rows']) != D['nrows'] or R['nlam'] != D['nlam']: raise Bad('row count of the file differs from the transcription')
        ins = {}
        for s, va, vb in R['rows']:
            if s == -1 and va == vb and len(va) == 1 and va[0][0] == -1: ins[tuple(va[0][1])] = int(va[0][2])
        file_cases[(k[0], k[1], frozenset(ins.items()))] = (D, R)
    stats = {'cases': len(mine), 'cones': 0, 'terms': 0, 'rows_used': 0, 'rules': {}}
    for c in mine:
        key = (c['order'], c['tau'], frozenset(c['inside'].items()))
        if key not in file_cases: raise Bad('my case %s %s is not certified in the file' % (c['order'], c['tau']))
        D, R = file_cases[key]
        rows = [(int(s), parse_vec(va), parse_vec(vb)) for s, va, vb in R['rows']]
        V = Validator(c); valid = {}
        leaves = set(); vol = Fraction(0)
        nl = max([D['nlam']] + [li + 1 for s, u, w in rows for v in (u, w) for li, t, sg in v if li is not None and li >= 0])
        Rg = Ring(nl)
        if len(c['lens']) != D['nlam']: raise Bad('number of lens parameters differs from my case')
        for cone in D['cones']:
            M = cone['M']
            if len(M) != 4 or any(len(r) != 4 or any(type(x) is not int or x < 0 for x in r) for r in M): raise Bad('bad cone')
            M = tuple(tuple(r) for r in M)
            if det4(M) == 0: raise Bad('singular cone')
            X = frame_X(c['order'], M, Rg)
            sig = {}
            if not cone['cert']: raise Bad('empty certificate')
            for m, mu, cc in cone['cert']:
                cc = Fraction(cc)
                if cc <= 0: raise Bad('non-positive multiplier')
                if not (0 <= m < len(rows)): raise Bad('row index')
                if m not in valid: valid[m] = V.check(*rows[m]); stats['rules'][valid[m]] = stats['rules'].get(valid[m], 0) + 1
                term = Rg.mono([(int(v), int(e)) for v, e in mu]) * flint.fmpq(cc.numerator, cc.denominator)
                sig[m] = sig[m] + term if m in sig else term
                stats['terms'] += 1
            tot = None
            for m, sm in sig.items():
                s, u, w = rows[m]; sl = row_slots(u, w, X, Rg)
                part = [sm * x * s for x in sl]
                tot = part if tot is None else [a + b for a, b in zip(tot, part)]
            if any(not x.is_zero() for x in tot): raise Bad('identity fails in a cone')
            leaves.add(M); stats['cones'] += 1
        stats['rows_used'] += len(valid)
        I4 = tuple(tuple(int(a == b) for b in range(4)) for a in range(4)); used = set()
        if not covered(I4, leaves, used): raise Bad('cones do not cover the chamber')
        if sum(volume(M) for M in used) != 1: raise Bad('volumes of the cover do not add up to 1')
    extra = len(file_cases) - len(mine)
    stats['extra_file_cases'] = extra
    return stats


if __name__ == '__main__':
    recs = {json.loads(l)['id']: json.loads(l) for l in open(sys.argv[1]) if json.loads(l)['perm'] == list(range(6))}
    ids = [int(x) for x in sys.argv[2:]] if len(sys.argv) > 2 else sorted(int(l.split()[1]) for l in open(f'{ROOT}/six-circle-arrangements/data/qlp_nonreal_6.txt'))
    ok = 0
    for i in ids:
        try:
            st = check(i, recs.get(i)); ok += 1; print(i, 'CONFIRMED', json.dumps(st), flush=True)
        except Bad as e:
            print(i, 'REFUSED', e, flush=True)
    print(f'mycheck: {ok} of {len(ids)} confirmed', flush=True)
