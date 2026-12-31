"""repo_dump.py -- transcribe the case enumeration of the first programs (pcert.cases, chi.passes_exact, case_key) into JSON lines.
This is the object under test; it runs the first programs (check/first) unchanged.  Run in check/work, python -B:
   NCW=1/4,1,4 PYTHONPATH=. python3.13 -B ../../a6-verify/frame_qlp/repo_dump.py OUT.jsonl  < lines "id [perm as c0,c1,..]" """
import sys, os, json, itertools
os.environ.setdefault('NCW', '1/4,1,4')
sys.path.insert(0, os.path.abspath(__file__).rsplit('/check/second/', 1)[0] + '/check/first')
import hyp_lp, qlp, pcert, chi, ckey
import prodverify


def enc_vec(v):
    out = []
    for li, t, s in v:
        assert not isinstance(li, dict)
        out.append([li if isinstance(li, int) else list(li), list(t), str(s)])
    return out


def main():
    jobs = []
    for ln in sys.stdin:
        p = ln.split()
        if not p: continue
        jobs.append((int(p[0]), [int(x) for x in p[1].split(',')] if len(p) > 1 else list(range(6))))
    B = hyp_lp.blocks(sorted({i for i, _ in jobs}), 6)
    with open(sys.argv[1], 'w') as f:
        for i, perm in jobs:
            A = ckey.relabel(B[i], perm) if perm != list(range(6)) else B[i]
            T = qlp.tdata(A)
            chi.MIXED = False; tr1 = chi.triples(A)
            chi.MIXED = True; tr2 = chi.triples(A)
            u = chi.coherent(A)
            cs = []
            for order, tau, bits, Fr, rows in pcert.cases(T):
                cs.append({'order': list(order), 'tau': list(tau), 'bits': list(bits), 'nlam': Fr.nv - 4,
                           'chi1': bool(chi.passes_exact(tr1, Fr, tau)), 'chi2': bool(chi.passes_exact(tr2, Fr, tau)),
                           'key': list(prodverify.case_key(order, tau, perm)), 'ckey': list(ckey.key(order, tau, perm)),
                           'rows': [[s, enc_vec(va), enc_vec(vb)] for s, va, vb in rows]})
            f.write(json.dumps({'id': i, 'perm': perm, 'u': {str(k): v for k, v in (u or {}).items()}, 'ntr1': len(tr1), 'ntr2': len(tr2),
                                'tr1': [list(x) for x in tr1], 'tr2': [list(x) for x in tr2], 'cases': cs}) + '\n')
            f.flush()
            print(i, perm, len(cs), file=sys.stderr, flush=True)


main()
