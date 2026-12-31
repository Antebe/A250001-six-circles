"""Certificates of proofs/angle/angle_certificates.json -> rows for the Lean checker.

For every certified arrangement: table from the code (tables.py), the rows in the order of lp_final.rows_of (K/N rows in
the order of ineq, then for every crossing pair the rows theta > 0 and 1 - theta > 0), multipliers scaled to natural numbers.
Every converted certificate is checked here with a Python copy of the Lean checker (exact integer arithmetic).

Choice of the certificate (option "prefer-n", the default): if the stored certificate uses a K row and
lean/work/nonly_certificates.json (made by lp_nonly.py: the same linear program without the K rows) has a certificate for the
arrangement, that one is taken.  So a K row is used only where no certificate without K rows was found.
With the option "stored" the stored certificates are converted as they are.

Output: lean/work/certs_lean.json (mode prefer-n) or lean/work/certs_lean_stored.json (mode stored):
        {index: {"regs": [...], "rows": [[w, kind, i, j, k, a, b, c] or [w, kind, i, j]], "src": ...}}"""
import csv, lzma, sys, os, json
from fractions import Fraction as Fr
from math import lcm
SIX = os.path.abspath(__file__).rsplit('/lean/', 1)[0]; W = SIX + '/lean/work'; os.makedirs(W, exist_ok=True)
import tables

def check(n, T, cert):
    """copy of checkAngle of CircleCount/AngleCert/Checker.lean"""
    const = 0; coef = {}
    def add(i, j, c): coef[(i, j)] = coef.get((i, j), 0) + c
    sg = lambda a, b: 1 if a == b else -1
    df = lambda a, b: 0 if a == b else 1
    anypos = False
    for row in cert:
        w, kind = row[0], row[1]
        if w < 0: return False
        if w > 0: anypos = True
        if kind in 'NK':
            i, j, k, a, b, c = row[2:]
            if not (i < j < k < n): return False
            if kind == 'N':
                if not (tables.cross(T, i, j) and tables.cross(T, i, k) and tables.cross(T, j, k)): return False
                if tables.occ(T, (i, j, k), (a, b, c)): return False
                const += w * (1 - df(a, b) - df(a, c) - df(b, c))
                add(i, j, -w * sg(a, b)); add(i, k, -w * sg(a, c)); add(j, k, -w * sg(b, c))
            else:
                if not all(tables.occ(T, (i, j, k), (x, y, z)) for x in (0, 1) for y in (0, 1) for z in (0, 1)): return False
                const += w * (df(a, b) + df(a, c) + df(b, c) - 1)
                add(i, j, w * sg(a, b)); add(i, k, w * sg(a, c)); add(j, k, w * sg(b, c))
        else:
            i, j = row[2:]
            if not (i < j < n and tables.cross(T, i, j)): return False
            if kind == 'lo': add(i, j, w)
            else: const += w; add(i, j, -w)
    return anypos and const <= 0 and all(v == 0 for v in coef.values())

def convert(n, T, ys, full):
    den = 1
    for _, v in ys: den = lcm(den, v.denominator)
    cert = []
    for k, v in ys:
        w = int(v * den); assert w > 0
        kind, idxs, bits = full[k]
        cert.append([w, kind, *idxs] + (list(bits) if bits is not None else []))
    return cert, den

if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'prefer-n'
    codes = [l.strip() for l in lzma.open(SIX + '/arrangements/arr_6.txt.xz', 'rt')]
    certs = json.load(open(SIX + '/proofs/angle/angle_certificates.json'))
    nonly = json.load(open(W + '/nonly_certificates.json')) if mode == 'prefer-n' else {}
    undrawn = [int(r['arrangement']) for r in csv.DictReader(open(SIX + '/proofs/index.csv'))]
    assert len(undrawn) == 8761 and len(set(undrawn)) == 8761
    assert set(int(k) for k in certs) <= set(undrawn) and set(nonly) <= set(certs)
    out = {}; nK = 0; nrows = 0; maxw = 0; maxden = 1; hist = {}; usesK = []; bad = []; nstoredK = 0; nrepl = 0
    for key in sorted(certs, key=int):
        idx = int(key); n, T = tables.table(codes[idx]); pairs, rows = tables.rows(n, T)
        bounds = []
        for (i, j) in pairs: bounds.append(('lo', (i, j), None)); bounds.append(('hi', (i, j), None))
        full = [(r[1], r[2], r[3]) for r in rows] + bounds                       # order of lp_final.rows_of
        fullN = [(r[1], r[2], r[3]) for r in rows if r[1] == 'N'] + bounds       # order of lp_nonly.rows_of
        cert, den = convert(n, T, [(k, Fr(v)) for k, v in certs[key]], full); src = 'stored'
        storedK = any(r[1] == 'K' for r in cert); nstoredK += storedK
        if storedK and key in nonly:
            cert, den = convert(n, T, [(k, Fr(v)) for k, v in nonly[key]], fullN); src = 'nonly'; nrepl += 1
            assert not any(r[1] == 'K' for r in cert)
        maxden = max(maxden, den); maxw = max(maxw, max(r[0] for r in cert))
        if not check(n, T, cert): bad.append(idx)
        k = any(r[1] == 'K' for r in cert); nK += k
        if k: usesK.append(idx)
        nrows += len(cert); hist[len(cert)] = hist.get(len(cert), 0) + 1
        out[idx] = {'regs': T, 'rows': cert, 'src': src}
    json.dump(out, open(W + ('/certs_lean.json' if mode == 'prefer-n' else '/certs_lean_stored.json'), 'w'))
    if mode == 'prefer-n': open(W + '/uses_K.txt', 'w').write(''.join('%d\n' % i for i in usesK))
    print('mode %s: certificates %d, accepted by the Python copy of the checker %d, rejected %s' % (mode, len(out), len(out) - len(bad), bad[:10]))
    print('stored certificates with a K row %d; replaced by a certificate without K rows %d' % (nstoredK, nrepl))
    print('with a K row %d, without %d; rows %d (max %d per certificate); largest multiplier %d; largest common denominator %d'
          % (nK, len(out) - nK, nrows, max(hist), maxw, maxden))
    print('regions per table: min %d max %d' % (min(len(v['regs']) for v in out.values()), max(len(v['regs']) for v in out.values())))
    print('kinds:', {k: sum(1 for v in out.values() for r in v['rows'] if r[1] == k) for k in ('N', 'K', 'lo', 'hi')})
