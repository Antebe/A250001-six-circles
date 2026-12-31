"""boxchk: my own checker for the box certificates of the key-flow class, proofs/keyflow/nodes/<map>_<key>.json.gz.

None of the first programs is used.  The arrangement is read from data/arr_6.txt (../tangent_collapse/arr.py), the cases and keys come from ../tangent_collapse/cases.py, the facts
of a case (sides, future signs, known signs, order "in front of") from tools/tanchk.Case, the rows from boxrows.py (proofs: ROWS.tex).
A file is confirmed when
  1. the map and the key of the file name and of the file agree;
  2. in the gauge of one of its parts EVERY case of my enumeration with this key is refuted by an entry of the file, directly or as the
     mirror image of a refuted case (the mirror case has the same drawings, ROWS.tex; the rows are compared anyway);
  3. an entry has one tree of boxes for each of the 14 search trees; a tree covers the cube up to finitely many planes x_e = const;
  4. on every leaf all rows are accepted, at least one of them is strict, and there are multipliers m > 0 (integers) with
     sum m (hi - x)^(D - n - j) (x - lo)^j row(x) = 0 identically.  The m are found on a grid (boxsys.py, exact solution over Q) and the
     identity is then checked again by expansion in monomials with integer coefficients (expand()); only this last check counts.
usage: boxchk.py [-o out.jsonl] [-s i/n] file ... | ALL      prints one line per file"""
import sys, os, json, gzip, time, itertools, collections
from fractions import Fraction
from math import gcd
import numpy as np
import flint
import boxrows as BR, boxsys as BS
from boxrows import CS, TK, FR, arr, Bad, dec, enc, pmul, padd_to

SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; NODES = SIX + '/proofs/keyflow/nodes'
SUB = list(itertools.combinations(range(6), 4)); PRIME = 2 ** 61 - 1
keystr = lambda k: ''.join('+' if x > 0 else '-' for x in k)


# ---------------------------------------------------------------- multipliers
def kernel(cols):
    """a positive integer vector m with sum m_i col_i = 0, by exact linear algebra; Bad if the kernel is not one line or not positive"""
    n = len(cols)
    if any(v.dtype == object for v in cols): M = np.array([v.ravel().astype(object) for v in cols], dtype=object)
    else: M = np.array([v.ravel() for v in cols])
    M = M[:, (M != 0).any(axis=0)]                                          # equations that are 0 = 0
    if n == 1: raise Bad('one column')
    N = flint.nmod_mat(n, M.shape[1], [int(v) % PRIME for v in M.ravel()], PRIME); R, rk = N.rref()
    if rk != n - 1: raise Bad(f'the columns have a kernel of dimension {n - rk} modulo a prime')
    piv = []; j = 0
    for a in range(rk):
        while int(R[a, j]) == 0: j += 1
        piv.append(j); j += 1
    S = M[:, piv]                                                           # n - 1 independent equations; the value of the last unknown is 1
    try: x = flint.fmpz_mat([[int(v) for v in S[:-1, k]] for k in range(rk)]).solve(flint.fmpz_mat([[-int(S[-1, k])] for k in range(rk)]))
    except ZeroDivisionError: raise Bad('the last column is needed by none')
    x = [x[a, 0] for a in range(rk)]; d = 1
    for v in x: q = int(v.q); d = d * q // gcd(d, q)
    m = [int(v.p) * (d // int(v.q)) for v in x] + [d]
    if min(m) <= 0: raise Bad('the only solution has a multiplier that is not positive')
    return m


def expand(R, box, D, cols, m):
    """sum m (h^(D - n - j) l^j) row(x) by expansion; {(product, monomial): integer} without zeros.  h = delta hi - delta x and
    l = delta x - delta lo with an integer delta_e for each edge; the rows are multiplied by delta^n, so that every column has the factor delta^D
    (Q2: the row with its own weight, times delta^D), as on the grid."""
    G = BS.Grid(box, D); de = G.del_; BF = BR.BoxFrame(box); mult = collections.defaultdict(dict); tot = {}
    h = [{0: int(hi * d), (1, BR.B1, BR.B2)[e]: -d} for e, ((lo, hi), d) in enumerate(zip(box, de))]; l = [{0: -int(lo * d), (1, BR.B1, BR.B2)[e]: d} for e, ((lo, hi), d) in enumerate(zip(box, de))]
    W = {}
    def weight(a, b):
        if (a, b) not in W:
            f = {0: 1}
            for e in range(3):
                for q in [h[e]] * a[e] + [l[e]] * b[e]: f = pmul(f, q)
            W[a, b] = f
        return W[a, b]
    for (r, j), c in zip(cols, m):
        if r[0] == 'Q2':
            f = 1
            for e in range(3): f *= de[e] ** D[e]
            for u, p in BF.q2(R, r).items(): padd_to(tot.setdefault(u, {}), p, c * f)
        else:
            n = R.row(r)[1]; padd_to(mult[r], weight(tuple(d - x - y for d, x, y in zip(D, n, j)), tuple(j)), c)
    for r, mu in mult.items():
        row, n, _ = R.row(r); f = 1
        for e in range(3): f *= de[e] ** n[e]
        for u, p in row.items(): padd_to(tot.setdefault(u, {}), pmul(p, mu), f)
    return {(u, a): c for u, p in tot.items() for a, c in p.items() if c}


# ---------------------------------------------------------------- the trees of boxes
def tree_leaves(t, box=((Fraction(0), Fraction(1)),) * 3, depth=0):
    """[(box, D, columns)] of a tree; the open boxes cover the open box of the root up to the planes x_e = (cut)"""
    if type(t) is not dict or depth > 60: raise Bad('bad tree')
    if 'split' in t:
        s = t['split']; e, p, q = s if type(s) is list else (s, 1, 2)
        if any(type(v) is not int for v in (e, p, q)) or not 0 <= e <= 2 or not 0 < p < q or 'rows' in t or type(t.get('parts')) is not list or len(t['parts']) != 2: raise Bad('bad split')
        lo, hi = box[e]; m = lo + (hi - lo) * Fraction(p, q)
        return [L for part, y in zip(t['parts'], ((lo, m), (m, hi))) for L in tree_leaves(part, box[:e] + (y,) + box[e + 1:], depth + 1)]
    D = BR.ints(t['deg'], 3, 0); cols = [(BR.name(r), BR.ints(j, 3, 0)) for r, L in t['rows'] for j in L]
    if not cols or len(set(cols)) != len(cols): raise Bad('empty leaf or repeated column')
    return [(box, D, cols)]


STRICT = ('P', 'C', 'N', 'F')


def check_entry(case, entry, stat):
    """refutes the case with the 14 trees of the entry or raises Bad; returns [(paths, box, D, columns, m)]"""
    B = entry.get('boxes')
    if type(B) is not list or len(B) != len(BR.TREES): raise Bad('not 14 trees')
    out = []
    for n, (t, tree) in enumerate(zip(B, BR.TREES)):
        P = BR.paths(tree); R = BR.ChartRows(case, P); L = tree_leaves(t); stat['splits'] += len(L) - 1
        for box, D, cols in L:
            for r, _ in cols:
                if r[0] != 'Q2': R.row(r)                                   # conditions of the rows (Bad if one fails)
            strict = sum(r[0] in STRICT for r, _ in cols)
            if not strict: raise Bad('a leaf without a strict row')
            if any(R.row(r)[2] != (r[0] in STRICT) for r, _ in cols if r[0] != 'Q2'): raise AssertionError('strictness')
            C, _ = BS.leaf_columns(R, box, D, cols); m = kernel(C)
            if min(m) <= 0 or expand(R, box, D, cols, m): raise Bad(f'the identity of a leaf fails (tree {n})')
            out.append((P, box, D, cols, m)); stat['leaves'] += 1; stat['columns'] += len(cols); stat['strict columns'] += strict; stat['bits'] = max(stat['bits'], max(m).bit_length())
            for k in {r for r, _ in cols}: stat['row ' + k[0]] += 1
    return out


def verify(fn, B, key, D, log=lambda s: None, code=None):
    """(True, '') or (False, reason); B and key: the claim (from the file name), D: the content of the file"""
    stat = collections.Counter(); info = {'map': B, 'key': key, 'parts': []}
    if type(D) is not dict or D.get('map') != B or D.get('key') != key: return False, 'the map or the key of the file differs from its name', info
    if type(key) is not str or len(key) != 15 or key[0] != '+' or set(key) - {'+', '-'}: return False, 'bad key', info
    if code is None: code = arr.read_codes(TK.DATA, [B])[B]
    A = arr.Arrangement(code).cxs(); why = 'no part'
    for q in D.get('parts') or []:
        p = tuple(q['perm'])
        if sorted(p) != list(range(6)): return False, 'bad gauge', info
        K = [(o, t, ch, cs) for o, t, ch, cs in CS.enumerate_cases(A, p) if keystr(cs['key']) == key]
        K0 = [(o, t, tuple(sorted(ch.items()))) for o, t, ch, cs in CS.enumerate_cases(A, p, use_orient=False) if keystr(CS.key_of(CS.geo(o).F, t, p)) == key]
        pi = {'perm': p, 'cases with the key': [(o, t) for o, t, _, _ in K], 'without the orientation rule': len(K0)}; info['parts'].append(pi)
        if not K: return True, 'no case with this key in this gauge', info
        if any(ch for _, _, ch, _ in K): why = 'a pair separated by all other circles: not supported'; continue
        E = {}
        for d in q['cases']: E.setdefault((tuple(d['order']), tuple(d['tau'])), []).append(d)
        done = {}; why = None
        for o, t, _, cs in K:
            for d in E.get((o, t), []):
                try:
                    if list(d['bits']): raise Bad('bits')
                    done[o, t] = check_entry(TK.Case(o, cs), d, stat), 'direct'; break
                except (Bad, KeyError, TypeError, ValueError) as e: why = f'case {o} {t}: {type(e).__name__ if not isinstance(e, Bad) else ""}{e}'
        for o, t, _, cs in K:
            if (o, t) in done: continue
            mo, mt = o[::-1], t[:5] + (-t[5],)
            if (mo, mt) not in done or done[mo, mt][1] != 'direct': why = why or f'case {o} {t} has no certificate'; break
            C = TK.Case(o, cs); C0 = TK.Case(mo, next(c for a, b, _, c in K if (a, b) == (mo, mt))); CR = {}; seen = set(); n = 0
            for P, box, D_, cols, m in done[mo, mt][0]:
                if P not in CR: CR[P] = BR.ChartRows(C, P[::-1]), BR.ChartRows(C0, P)
                R2, R1 = CR[P]; BF = BR.BoxFrame(box)
                for r, _j in cols:
                    if (P, r, box if r[0] == 'Q2' else None) in seen: continue
                    seen.add((P, r, box if r[0] == 'Q2' else None)); n += 1
                    if r[0] == 'Q2': same = BF.q2(R2, BR.flip(r)) == BF.q2(R1, r)
                    else: same = R2.row(BR.flip(r)) == R1.row(r)
                    if not same: raise AssertionError(('mirror row', r))
            done[o, t] = None, 'mirror'; stat['rows compared in the mirror case'] += n
        if len(done) == len(K): info['stat'] = dict(stat); pi['how'] = [(o, t, w) for (o, t), (_, w) in done.items()]; return True, '', info
    return False, why, info


def main():
    a = sys.argv[1:]; out = None; shard = (0, 1)
    if a[:1] == ['-o']: out = open(a[1], 'a'); a = a[2:]
    if a[:1] == ['-s']: shard = tuple(int(x) for x in a[1].split('/')); a = a[2:]
    good = tot = 0
    if a == ['ALL']: a = sorted(os.path.join(NODES, f) for f in os.listdir(NODES) if f.endswith('.json.gz')); a.sort(key=os.path.getsize)
    for fn in a[shard[0]::shard[1]]:
        b = os.path.basename(fn)[:-len('.json.gz')]; B, key = b.split('_'); t0 = time.time(); tot += 1
        try:
            with gzip.open(fn, 'rt') as f: D = json.load(f)
            ok, why, info = verify(fn, int(B), key, D)
        except (Bad, KeyError, TypeError, ValueError, IndexError) as e: ok, why, info = False, f'{type(e).__name__}: {e}', {}
        good += ok; info.update(file=b, ok=ok, why=why, seconds=round(time.time() - t0, 1)); print(B, key, 'CONFIRMED' if ok else 'NOT CONFIRMED', why, info.get('stat', {}).get('leaves', ''), 'leaves', f'{time.time() - t0:.0f}s', flush=True)
        if out: out.write(json.dumps(info) + '\n'); out.flush()
    print(good, 'of', tot, 'confirmed', flush=True)


if __name__ == '__main__': main()
