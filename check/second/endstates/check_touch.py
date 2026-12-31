"""check_touch.py -- my check of the touchpt end states:  chart, facts and cases of signs from arr.py, facts.py, chart.py, system.py;  the inequality proofs with refute.py.
usage: check_touch.py [lemma numbers]      env CERTS = the directory with the certificate files"""
import sys, os, json, gzip, time, resource
import arr, system, refute
from chart import NAMES, CTX, GEN
HERE = os.path.dirname(os.path.abspath(__file__)); SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; DIR = os.environ.get('CERTS', SIX + '/proofs/keyflow/touchpt')
ALL = [0, 3, 5, 6, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 33, 44, 63, 95, 112, 120, 128, 145, 158, 165]


def rows_of(ch, polys, sg, F):
    """the irreducible polynomials with their signs, as polynomials > 0 in the absolute values of the parameters"""
    sub = [GEN[n] * sg.get(n, 1) for n in NAMES]; out = []
    for k, p in enumerate(polys):
        if k in F: r = p.compose(*sub, ctx=CTX) * F[k]; out.append({tuple(map(int, m)): int(c) for m, c in r.to_dict().items()})
    return out


def check(n, d=None, maps=arr.read_maps()):
    """raises an exception if the end state n is not excluded by the certificate;  returns statistics"""
    d = d or json.load(gzip.open(f'{DIR}/{n}.json.gz')); S = arr.State(maps[d['map']], d['key'], d['Z'], d['W']); ch, F, FF, polys, so = system.build(S, d); res = []
    names = [m for m in NAMES if m[0] == 'x' and int(m[1:]) < ch.n]
    for sg, sF, rel, G in system.sign_cases(ch, FF, polys, so):
        if rel: raise arr.Bad('relations between unknown signs')                                     # does not occur:  every polynomial has a known sign
        R = rows_of(ch, polys, sg, sF); errs = []
        for name, cert in d['cases'].items():                                                        # one of the certificates of the file has to refute this case
            try: res.append((''.join('+' if sg[m] > 0 else '-' for m in names), refute.check(NAMES, R, cert))); break
            except refute.Refused as e: errs.append(f'{name}: {e}')
        else: raise refute.Refused('; '.join(errs))
    return {'facts': len(F), 'polynomials': len(polys), 'cases': res, 'change': ch.perturb, 'why': ch.why, 'rest': so.rest if so else None}


if __name__ == '__main__':
    for n in sys.argv[1:] or ALL:
        t = time.time()
        try: r = check(n); print('lemma', n, 'CONFIRMED', 'facts', r['facts'], 'cases', r['cases'], 'small change', r['change'], f'{time.time() - t:.1f}s', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 2 ** 20, 'MB', flush=True)
        except (arr.Bad, refute.Refused) as e: print('lemma', n, 'NOT confirmed:', type(e).__name__, e, f'{time.time() - t:.1f}s', flush=True)
