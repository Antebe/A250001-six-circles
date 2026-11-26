"""ckey: gauge-independent key of a plane-frame case = the chirotope of the six ORIENTED planes tau_c H_c (signs of the 15 4x4 minors, original circle
labels), up to a global sign (mirror image / orientation of the gauge map).  A realization has one key; in every gauge it lies in a case with that key.
usage: ckey.py id [id ..]      prints, per chi mode, the key sets of the six gauges (free circle f, unit 5 or 4) and their intersection"""
import sys, os, itertools, hyp_lp
sys.path.insert(0, 'work_qlp'); import qlp, chi, pcert
from pcert import peval
SUB = list(itertools.combinations(range(6), 4))


def perm(f, u):
    r = [c for c in range(6) if c not in (f, u)]; p = [0] * 6; p[f] = 5; p[u] = 4
    for k, c in enumerate(r): p[c] = k
    return p


def relabel(A, p):
    A = dict(A); A['C'] = {p[c]: L for c, L in A['C'].items()}; A['X'] = {v: (p[a], p[b]) for v, (a, b) in A['X'].items()}; A['S'] = {(v, p[o]): s for (v, o), s in A['S'].items()}
    return A


def key(order, tau, p):
    """p: original circle -> gauge label.  15 signs s_S = prod tau * sign det of the planes of S (original labels, increasing), normalised s_first = +1"""
    Fr = pcert.Frame(6, order, 0); H = [[int(peval(q, [1, 2, 3, 5])) for q in row] for row in Fr.H]; out = []
    for S in SUB:
        d = chi.idet([H[p[x]] for x in S]); assert d != 0; s = 1 if d > 0 else -1
        for x in S: s *= tau[p[x]]
        out.append(s)
    return tuple(x * out[0] for x in out)


def keysets(A0, mixed, gauges=None):
    """{f: {key: [case, ..]}} over the gauges (free circle f); mixed None: no orientation rule, False: cap rule, True: both rules"""
    out = {}
    for f in (range(6) if gauges is None else gauges):
        p = perm(f, 5 if f != 5 else 4); A = relabel(A0, p); T = qlp.tdata(A); chi.MIXED = bool(mixed); G = {}
        for case in (pcert.cases(T) if mixed is None else chi.cases(A, T)): G.setdefault(key(case[0], case[1], p), []).append(case)
        out[f] = (p, A, T, G)
    return out


_FR = {}


def frames():
    """per order: (symbolic frame, integer planes at g = (1,2,3,5), signs of the 15 minors in gauge labels)"""
    if not _FR:
        for order in itertools.permutations(range(5)):
            Fr = pcert.Frame(6, order, 0); H = [[int(peval(q, [1, 2, 3, 5])) for q in row] for row in Fr.H]
            _FR[order] = (Fr, H, {S: (1 if chi.idet([H[x] for x in S]) > 0 else -1) for S in SUB})
    return _FR


def keysets_fast(A0, mixed):
    """as keysets, but the gauges f != 5 only enumerate the (order, tau) whose key occurs in gauge 5 (the other cases cannot matter: a realization has
    one key and it must occur in every gauge).  Same generator of test points as pcert.cases"""
    import numpy as np
    out = keysets(A0, mixed, [5]); want = set(out[5][3]); FR = frames()
    for f in range(5):
        p = perm(f, 5); A = relabel(A0, p); T = qlp.tdata(A); chi.MIXED = bool(mixed); G = {}; rng = np.random.default_rng(0)
        tr = chi.triples(A) if mixed is not None else None; assert mixed is None or tr is not None
        four = [q for q, vs in sorted(T['pairs'].items()) if all(vs[0][k] != vs[1][k] for k in vs[0])]
        par = lambda t: (-1) ** sum(1 for a in range(4) for b in range(a + 1, 4) if t[a] > t[b])          # rows are taken in the order of the original labels
        gs = [(tuple(sorted(p[x] for x in S)), par([p[x] for x in S])) for S in SUB]
        for order in itertools.permutations(range(5)):
            Fr, H, D = FR[order]; g = rng.uniform(0.5, 2.0, size=4)
            for tau in [(1,) + t for t in itertools.product((1, -1), repeat=5)]:
                k = [D[S] * sg * tau[S[0]] * tau[S[1]] * tau[S[2]] * tau[S[3]] for S, sg in gs]; k = tuple(x * k[0] for x in k)
                if k not in want: continue
                for bits in itertools.product((0, 1), repeat=len(four)):
                    r = pcert.describe(T, Fr, g, tau, dict(zip(four, bits)))
                    if r is None: continue
                    case = (order, tau, bits, pcert.Frame(6, order, r[2]), r[0])
                    if tr is None or chi.passes_exact(tr, case[3], tau): G.setdefault(k, []).append(case)
        out[f] = (p, A, T, G)
    return out


if __name__ == '__main__':
    ids = [int(x) for x in sys.argv[1:]]; B = hyp_lp.blocks(ids, 6)
    for i in ids:
        for mixed, name in ((None, 'no rule'), (False, 'cap rule'), (True, 'both rules')):
            K = keysets(B[i], mixed); I = set.intersection(*[set(v[3]) for v in K.values()]); U = set.union(*[set(v[3]) for v in K.values()])
            print(i, f'{name:10s}', 'cases per gauge', [sum(len(c) for c in K[f][3].values()) for f in range(6)], 'keys per gauge', [len(K[f][3]) for f in range(6)], 'union', len(U), 'intersection', len(I), flush=True)
