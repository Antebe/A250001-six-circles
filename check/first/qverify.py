"""qverify: independent exact check of plane-frame certificates (proofs/qlp/<id>.json.gz).
For each id: (1) re-enumerate the consistent cases (order, tau, bits) with their rows from the arrangement alone and require
the certificate file to list exactly these cases; (2) per case, require the certified cones to cover the whole chamber cone
(leaves of a longest-edge bisection tree rooted at the identity); (3) per cone, check the Farkas identity
    sum_m c * mu * s_m * M_m(g(M g'), lambda) = 0,  c > 0 rational,  only strict rows,
in exact rational arithmetic.  Prints "6 <id> qlp" for every fully verified id (stdout), diagnostics on stderr.
usage: NCW=... python3 qverify.py < ids      (NCW must equal the value stored in the certificate)"""
import sys, os, json, gzip
from fractions import Fraction
import hyp_lp
import qlp, pcert, subdiv, exact
CERTDIR = os.environ.get('CERTDIR', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'proofs', 'qlp'))


import chi


def covered(M, have, depth=0):
    key = tuple(map(tuple, M))
    if key in have: return True
    if depth > 40: return False
    return all(covered(c, have, depth + 1) for c in subdiv.split(M))


def verify(i, T, A=None):
    try:
        with gzip.open(f'{CERTDIR}/{i}.json.gz', 'rt') as f: C = json.load(f)
    except OSError: return 'no certificate file'
    if C['id'] != i or C['ncw'] != os.environ.get('NCW', '1'): return 'id / NCW mismatch'
    assert not pcert.VERT and not pcert.RCS
    subdiv.VSPLIT = int(C.get('vsplit', 0))          # split rule used by the cover check
    chi.MIXED = int(C.get('chi', 0)) == 2                                        # 2: also (cap, interleaved pair) triples
    cs = list(chi.cases(A, T) if int(C.get('chi', 0)) else pcert.cases(T))     # chirality filter: see chi.py
    if len(cs) != len(C['cases']): return f'case count {len(C["cases"])} != {len(cs)}'
    for (order, tau, bits, Fr, rows), D in zip(cs, C['cases']):
        if list(order) != D['order'] or list(tau) != D['tau'] or list(bits) != D['bits'] or len(rows) != D['nrows'] or Fr.nv - 4 != D['nlam']: return 'case mismatch'
        have = set()
        for cone in D['cones']:
            M = cone['M']
            if any(type(x) is not int or x < 0 for r in M for x in r): return 'bad cone'
            cert = [(m, tuple((int(v), int(e)) for v, e in mu), Fraction(c)) for m, mu, c in cone['cert']]
            if any(not (0 <= m < len(rows)) or rows[m][0] not in (1, -1) or any(e < 1 or not (0 <= v < Fr.nv) for v, e in mu) or list(mu) != sorted(set(mu)) for m, mu, c in cert): return 'bad certificate entry'
            if not exact.check(subdiv.SFrame(order, Fr.nv - 4, M), rows, cert): return 'identity fails'
            have.add(tuple(map(tuple, M)))
        if not covered(subdiv.I4, have): return 'cones do not cover the chamber'
    return None


if __name__ == '__main__':
    ids = [int(x.split()[0]) for x in sys.stdin if x.strip()]; B = hyp_lp.blocks(ids, 6); ok = 0
    for i in ids:
        r = verify(i, qlp.tdata(B[i]), B[i])
        if r is None: ok += 1; print(6, i, 'qlp', flush=True)
        else: print(i, 'REJECTED:', r, file=sys.stderr, flush=True)
    print(f'qverify: {ok} of {len(ids)} verified', file=sys.stderr)
