"""cmp_cases: for every certificate, every gauge (part) of it: my own case list (myframe) against the repository's (pcert / chi), the
certified cases of the file against my list, and the key logic of Lemma 10.3 with my own keys.
Run with cwd = six-circle-arrangements/src (the repository's modules are imported for the comparison only), python -B.
usage: cmp_cases.py ID ...   -> one JSON line per id on stdout"""
import sys, os, json, itertools, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import myarr, myframe
sys.path.insert(0, os.getcwd()); sys.path.insert(0, 'work_qlp'); import qlp, pcert, chi, hyp_lp

CODES = myarr.load_codes('../data/arr_6.txt')

def repo_rows(rows):
    """the linear rows of a repository case in my notation (s, a, b), a <= b, the inside points with future signs, the arcs"""
    lin = set(); ins = {}; arcs = set()
    have = {(sg, va, vb) for sg, va, vb in rows if va == vb and len(va) == 2}
    for sg, va, vb in rows:
        if len(va) == 1 and len(vb) == 1 and va[0][0] == -1 and vb[0][0] == -1:
            a, b = sorted((tuple(va[0][1]), tuple(vb[0][1]))); s = sg * va[0][2] * vb[0][2]; lin.add((s, a, b))
            if a == b and s == -1: ins[a] = None
        if sg == -1 and len(va) + len(vb) == 3:
            one, two = (va, vb) if len(va) == 1 else (vb, va)
            if len(one) == 1 and len(two) == 2 and one[0][0] == -1 and two[0][0] == -1 and type(two[1][0]) is int and two[1][0] >= 0 and (-1, two, two) in have:
                arcs.add((tuple(one[0][1]), one[0][2], frozenset({(tuple(two[0][1]), two[0][2]), (tuple(two[1][1]), two[1][2])})))
        if sg == -1 and len(va) == 1 and va == vb and va[0][0] == -1: ins[tuple(va[0][1])] = va[0][2]
    return frozenset(lin), ins, frozenset(arcs)

def my_arcs(alt):
    return frozenset((X, c, frozenset({(P, cP), (R, cR)})) for X, c in alt['inside'].items() for P, cP, R, cR in alt['arcs'])

def run(i):
    t0 = time.time(); sk = json.load(open(os.path.join(HERE, 'hdr', f'{i}.skel.json')))
    chif = int(sk.get('chi', 0)); parts = sk['parts'] if 'parts' in sk else [{'perm': sk.get('perm'), 'cases': sk['cases']}]
    arr = myarr.Arr(CODES[i]); B = hyp_lp.blocks([i], 6)[i]
    rep = {'id': i, 'chi': chif, 'parts': len(parts), 'problems': []}
    res_keys = []; per_part = []
    for pn, part in enumerate(parts):
        p = part.get('perm') or list(range(6))
        if type(p) is str: p = [int(x) for x in p.split(',')] if p else list(range(6))
        # mine
        myframe_mixed = chif == 2
        mine = enumerate_mine(arr, p, chif)
        # repository
        A = dict(B); A['C'] = {p[c]: L for c, L in B['C'].items()}; A['X'] = {v: (p[a], p[b]) for v, (a, b) in B['X'].items()}; A['S'] = {(v, p[o]): s for (v, o), s in B['S'].items()}
        T = qlp.tdata(A); chi.MIXED = chif == 2
        theirs = list(chi.cases(A, T) if chif else pcert.cases(T))
        tset = {}
        for order, tau, bits, Fr, rows in theirs:
            lin, ins, arcs = repo_rows(rows); tset[(tuple(order), tuple(tau), lin, arcs)] = tuple(bits)
        mset = {}
        for order, tau, alt, key in mine:
            mset[(tuple(order), tuple(tau), frozenset(myframe.linear_rows(alt)), my_arcs(alt))] = (alt, key)
        only_mine = [k for k in mset if k not in tset]; only_theirs = [k for k in tset if k not in mset]
        if only_mine: rep['problems'].append(f'part {pn}: {len(only_mine)} cases of mine missing in the repository enumeration')
        # the certified cases of the file must be cases of mine; bits -> my case through the repository row set
        bymap = {(k[0], k[1], b): k for k, b in tset.items()}
        good = set(); n_cert = 0
        for Dc in part['cases']:
            k = bymap.get((tuple(Dc['order']), tuple(Dc['tau']), tuple(Dc['bits'])))
            if k is None: rep['problems'].append(f'part {pn}: certified case {Dc["order"]} {Dc["tau"]} {Dc["bits"]} not in the repository list'); continue
            if k not in mset: rep['problems'].append(f'part {pn}: certified case {Dc["order"]} {Dc["tau"]} {Dc["bits"]} is not one of my cases'); continue
            good.add(k); n_cert += 1
        keys = {}
        for k, (alt, key) in mset.items(): keys[key] = keys.get(key, True) and k in good
        res_keys.append(keys)
        per_part.append({'perm': p, 'mine': len(mset), 'theirs': len(tset), 'only_mine': len(only_mine), 'only_theirs': len(only_theirs), 'certified': n_cert,
                         'keys': len(keys), 'keys_refuted': sum(keys.values())})
    first = res_keys[0]
    unref = [k for k in first if not any(kk.get(k, True) for kk in res_keys)]
    if unref: rep['problems'].append(f'{len(unref)} keys of the first gauge not refuted in any gauge')
    rep['part_info'] = per_part; rep['keys_first'] = len(first); rep['ok'] = not rep['problems']; rep['sec'] = round(time.time() - t0, 1)
    return rep

def enumerate_mine(arr, p, chif):
    X, S, C, pairs = arr.relabel(p)
    if chif == 0: return myframe.enumerate_cases(arr, p, orient=False)
    if chif == 2: return myframe.enumerate_cases(arr, p, orient=True)
    # chi = 1: only the three-cap rule
    trips = [t for t in myframe.orient_triples(C, X, S) if _is_r1(C, X, t)]
    old = myframe.orient_triples
    try:
        myframe.orient_triples = lambda C_, X_, S_, N=6: trips
        return myframe.enumerate_cases(arr, p, orient=True)
    finally: myframe.orient_triples = old

def _is_r1(C, X, t):
    c, (x, y, z), a = t; L = C[c]; lab = [next(o for o in X[v] if o != c) for v in L]; seq = [l for l in lab if l in (x, y, z)]
    return sum(seq[q] == seq[(q + 1) % 6] for q in range(6)) == 3

if __name__ == '__main__':
    for a in sys.argv[1:]:
        try: r = run(int(a))
        except Exception as e:
            import traceback; r = {'id': int(a), 'ok': False, 'problems': ['exception: ' + repr(e)], 'tb': traceback.format_exc()[-800:]}
        print(json.dumps(r), flush=True)

def my_arcs_pairs(alt):
    """the arcs as sets {(P, cP), (R, cR)} of signed end rays"""
    return frozenset(frozenset({(P, cP), (R, cR)}) for P, cP, R, cR in alt['arcs'])
