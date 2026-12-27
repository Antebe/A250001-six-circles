"""audit.py: the whole result again from the inputs, without any stored list of results.

Trusted inputs: the drawings data/wit_*.txt, data/witint_6.txt, the certificates (../certs, data/hyp_cert_6.txt) and the programs.  Everything else is made again in the run directory ../audit (links to
the programs, own data/): the arrangements (enum), their automorphisms (autos), the drawn ones (verify, verify_int), the excluded ones (inherit, one exact checker per class of certificates, flow), the
undecided ones and the bounds (status.py, count.py).  No list of src/data is read before the comparison at the end; the ids of a class are the names of its certificate files.
Order of the proofs:  stage 1 = five circles, inherit, angle, lorentz, hyp, qlp, prod, collapse, tangent and the flow rules after them;  stage 2 = keyflow, whose files may cite maps without a drawing:
keyverify.py accepts a citation only if the map was excluded in stage 1;  then the flow rules again.  So no proof depends on itself.
usage: python3.13 audit.py [JOBS (8)] [MEMORY in GB (12)]        a second call goes on where the first one stopped;  the log is ../audit/audit.log
needs: setup_clone.sh, build.sh enum.cpp autos.cpp inherit.cpp flow.cpp (done here when a program is missing)"""
import sys, os, glob, gzip, json, re, subprocess, threading, time, hashlib
JOBS = int(sys.argv[1]) if len(sys.argv) > 1 else 8; MEM = float(sys.argv[2]) if len(sys.argv) > 2 else 12
SRC = os.path.dirname(os.path.abspath(__file__)); RUN = os.path.join(SRC, '..', 'audit'); KNOWN = {3: 3, 4: 21, 5: 984, 6: 609423}      # connected arrangements of 3 .. 6 pseudocircles on the sphere (Felsner, Scheucher)
PLANE = {1: 1, 2: 3, 3: 14, 4: 173, 5: 16951}                                              # OEIS A250001
CLASS = {'qlp': ('../certs/qlp', 'qverify.py'), 'prod': ('../certs/prod', 'prodverify.py'), 'collapse': ('../certs/collapse', 'colverify.py'), 'tangent': ('../certs/tangent', 'tanverify.py'), 'keyflow': ('../certs/keyflow', 'keyverify.py')}
os.makedirs(RUN + '/run/data', exist_ok=True); os.chdir(RUN + '/run'); os.makedirs('out', exist_ok=True); LOCK = threading.Lock()


def log(*a):
    s = time.strftime('%d %b %H:%M:%S ') + ' '.join(map(str, a))
    with LOCK: print(s, flush=True); open('../audit.log', 'a').write(s + '\n')


def fail(s): log('AUDIT FAILED:', s); sys.exit(1)


def sh(c, **k): return subprocess.run(['bash', '-c', 'set -o pipefail; . ./prover_env.sh; export PYTHONPATH=$N6_PYLIB:$PWD TMPDIR=$PWD/tmp_sort OMP_NUM_THREADS=1; ' + c], capture_output=True, text=True, **k)


def need(c, **k):
    r = sh(c, **k)
    if r.returncode: fail(f'{c}: {r.stderr[-300:]}')
    return r


def once(f, c, **k):
    """the output of c in the file f, once"""
    if not os.path.exists(f): need(f'{c} > {f}.new', **k); os.rename(f + '.new', f)


def ids(f, k=1): return {int(l.split()[k]) for l in open(f) if l.strip()}
def put(f, S, why): open(f, 'w').writelines(f'6 {i} {why}\n' for i in sorted(S))


def setup():
    for f in os.listdir(SRC):
        if f not in ('data', 'logs', 'tmp_sort', '__pycache__') and not os.path.lexists(f): os.symlink(os.path.join(SRC, f), f)
    for d in ('logs', 'tmp_sort'): os.makedirs(d, exist_ok=True)
    if not os.path.lexists('../certs'): os.symlink('../certs', '../certs')
    for f in glob.glob(SRC + '/../data/wit*.txt') + [SRC + '/../data/hyp_cert_6.txt']:
        if not os.path.lexists('data/' + os.path.basename(f)): os.symlink(f, 'data/' + os.path.basename(f))
    miss = [t for t in ('enum', 'autos', 'inherit', 'flow') if not os.path.exists(f'{SRC}/{t}')]
    if miss: subprocess.run(['bash', SRC + '/build.sh'] + [t + '.cpp' for t in miss], check=True); [os.path.lexists(t) or os.symlink(f'{SRC}/{t}', t) for t in miss]


def enumeration():
    open('data/arr_2.txt', 'w').write('1013121100030201\n'); once('data/aut_2.txt', './autos 2')                 # two circles that cross
    for n in range(3, 7):
        if not os.path.exists(f'data/arr_{n}.done'): need(f'env -u OMP_NUM_THREADS ./enum {n}'); open(f'data/arr_{n}.done', 'w')
        m = sum(1 for _ in open(f'data/arr_{n}.txt')); once(f'data/aut_{n}.txt', f'./autos {n}')
        if m != KNOWN[n]: fail(f'{m} arrangements of {n} pseudocircles')
        log(f'{n} pseudocircles: {m} connected arrangements on the sphere, sha256', hashlib.sha256(open(f'data/arr_{n}.txt', 'rb').read()).hexdigest()[:16])


def lorentz(n, I): return need(f'./angdump3 {n} | CERTDIR=../certs/lorentz python3.13 lbfp_check.py', input=''.join(f'{i}\n' for i in I)).stdout


def small():
    """the arrangements of up to five circles:  drawings for all but four, a certificate for these four, the known numbers"""
    for n in (3, 4, 5): once(f'data/verified_{n}.txt', f'./verify {n} data/wit_{n}.txt')
    bad = set(range(984)) - ids('data/verified_5.txt', 0); r = lorentz(5, sorted(bad))
    if any(len(ids(f'data/verified_{n}.txt', 0)) != KNOWN[n] for n in (3, 4)) or len(re.findall(r'^\d+ OK', r, re.M)) != len(bad): fail('five circles: ' + r)
    open('data/nonreal_5.txt', 'w').writelines(f'5 {i}\n' for i in sorted(bad)); r = need('python3 count.py 5 data/nonreal_5.txt').stdout; v = [int(x) for x in re.findall(r'TOTAL \(mirror-identified\)=(\d+)', r)]
    log('five circles: without a drawing', sorted(bad), 'numbers of arrangements in the plane', v)
    if v[-len(PLANE):] != list(PLANE.values()): fail('the known numbers ' + r[-500:])


def drawings():
    w = ' '.join(sorted(f for f in glob.glob('data/wit_6*.txt'))); once('out/verified_a.txt', f'env -u OMP_NUM_THREADS ./verify 6 {w}'); once('out/verified_b.txt', './verify_int 6 data/witint_6.txt')
    R = ids('out/verified_a.txt', 0) | ids('out/verified_b.txt', 0); open('data/verified_6.txt', 'w').writelines(f'{i}\n' for i in sorted(R)); log('six circles: with a verified drawing', len(R))


def pool(tasks):
    """tasks (name, GB, function), at most JOBS at a time and MEM GB together"""
    tasks = sorted(tasks, key=lambda t: -t[1]); busy = []; C = threading.Condition()

    def work(t):
        try: t[2]()
        except SystemExit: pass
        except Exception as e: log(t[0], type(e).__name__, e)
        with C: busy.remove(t); C.notify()
    with C:
        while tasks or busy:
            t = next((t for t in tasks if len(busy) < JOBS and (not busy or sum(x[1] for x in busy) + t[1] <= MEM)), None)
            if t: tasks.remove(t); busy.append(t); threading.Thread(target=work, args=(t,)).start()
            else: C.wait()


def files(d): return {int(m[1]): None for f in os.listdir(d) for m in [re.match(r'(\d+)\.json\.gz(\.part\d\d)?$', f)] if m}


def one(c, i):
    """the check of one certificate file: out/<class>_<id> holds the line of the checker"""
    f = f'out/{c}_{i}'
    if os.path.exists(f): return
    t = time.time(); r = sh(f'NCW={"1/4,1,4" if c == "qlp" else "1"} python3.13 work_qlp/{CLASS[c][1]}', input=f'{i}\n'); ok = r.stdout == f'6 {i} {c}\n'; log(c, i, 'OK' if ok else 'NOT VERIFIED ' + r.stderr[-300:], f'{time.time() - t:.0f}s')
    if ok: open(f, 'w').write(r.stdout)


def tasks(c):
    d = CLASS[c][0]; size = lambda i: sum(os.path.getsize(f) for f in glob.glob(f'{d}/{i}.json.gz*')) / 1e9
    return [(f'{c} {i}', 21 if (c, i) == ('prod', 100854) else .3 + 10 * size(i), lambda c=c, i=i: one(c, i)) for i in files(d)]      # 100854: measured


def collect(c):
    S = {i for i in files(CLASS[c][0]) if os.path.exists(f'out/{c}_{i}')}; log(f'{c}: {len(S)} of {len(files(CLASS[c][0]))} certificates verified')
    if len(S) < len(files(CLASS[c][0])): fail(c)
    return S


def packed(name, I, f):
    """classes with many small certificates, in portions"""
    I = sorted(I); L = [I[k::4 * JOBS] for k in range(4 * JOBS)]

    def run(k):
        g = f'out/{name}.{k}'
        if L[k] and not os.path.exists(g): r = f(L[k]); open(g, 'w').write(r)
    pool([(f'{name} {k}', .3, lambda k=k: run(k)) for k in range(len(L))]); S = {int(x) for k in range(len(L)) if L[k] for x in re.findall(r'^(\d+) OK', open(f'out/{name}.{k}').read(), re.M)}
    log(f'{name}: {len(S)} of {len(I)} certificates verified')
    if S != set(I): fail(f'{name} {sorted(set(I) - S)[:20]}')
    return S


def state(aux):
    """flow rules, undecided arrangements, bounds"""
    open('data/aux_nonreal_6.txt', 'w').writelines(f'6 {i} {c}\n' for c, S in aux.items() for i in sorted(S)); open('data/flow_nonreal_6.txt', 'w').close(); open('data/external_nonreal_6.txt', 'w').close()
    need('env -u OMP_NUM_THREADS EDGEPIN=1 EDGEPIVOT=1 PIVOT=1 ./flow'); r = need('python3 status.py').stdout; log(re.sub(r'\s*\n', ' | ', r)[:1200]); return ids('data/undecided_6.txt', 0), r


def control():
    """the flow rules and the lists on every drawn arrangement:  a rule that excludes a drawing would show an error in a rule or in a list"""
    N = 30

    def run(k):
        f = f'out/flowtest.{k}'
        if not os.path.exists(f): r = need(f'STRIDE={N} OFFSET={k} EDGEPIN=1 EDGEPIVOT=1 PIVOT=1 ./flow test 2>&1 | grep -v "successors computed"').stdout; open(f, 'w').write(r)
    pool([(f'control {k}', 2.5, lambda k=k: run(k)) for k in range(N)]); R = [open(f'out/flowtest.{k}').read() for k in range(N)]; bad = sum(x.count('SOUNDNESS VIOLATION') for x in R)
    log('control: flow rules on', sum(int(re.search(r'undecided (\d+)', x)[1]) for x in R), 'drawn arrangements,', bad, 'of them excluded')
    if bad or any('round 1: 0 new' not in x for x in R): fail('control')


def main():
    log('AUDIT', subprocess.run(['git', '-C', SRC, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip(), f'{JOBS} jobs, {MEM} GB'); setup(); enumeration(); small(); drawings()
    once('data/inherit_6.txt', './inherit 6'); log('inherit:', len(ids('data/inherit_6.txt')))
    P = '../certs/angle/angle_6.jsonl.gz'; A = [json.loads(l)['id'] for l in gzip.open(P, 'rt')]
    put('data/angle_nonreal_6.txt', packed('angle', A, lambda I: need(f'./angdump3 6 | PACKED={P} python3.13 check_cert.py', input=''.join(f'{i}\n' for i in I)).stdout), 'angle')
    put('data/lorentz_nonreal_6.txt', packed('lorentz', [int(f[2:].split('.')[0]) for f in os.listdir('../certs/lorentz') if f.startswith('6_')], lambda I: lorentz(6, I)), 'lorentz')
    once('data/hyp_nonreal_6.txt', 'python3.13 hyp_cert.py check < data/hyp_cert_6.txt'); log('hyp:', len(ids('data/hyp_nonreal_6.txt')), 'of', sum(l.startswith('H ') for l in open('data/hyp_cert_6.txt')))
    pool([t for c in ('qlp', 'prod', 'collapse', 'tangent') for t in tasks(c)]); aux = {c: collect(c) for c in ('qlp', 'prod', 'collapse', 'tangent')}
    U, _ = state(aux); K = set(files(CLASS['keyflow'][0])); log('stage 1:', len(U), 'undecided;', len(U - K), 'of them without a file of the class keyflow')
    pool(tasks('keyflow')); aux['keyflow'] = collect('keyflow'); U, r = state(aux); log('stage 2:', len(U), 'undecided', sorted(U)[:20])
    b = [int(x) for x in re.findall(r'TOTAL \(mirror-identified\)=(\d+)', r)]; log('RESULT:', len(U), 'undecided, bounds', b)
    control()
    for f in ('arr_6', 'aut_6', 'verified_6', 'inherit_6', 'angle_nonreal_6', 'lorentz_nonreal_6', 'hyp_nonreal_6', 'aux_nonreal_6', 'flow_nonreal_6', 'undecided_6'):
        s = set(open(f'data/{f}.txt')); q = f'{SRC}/../data/{f}.txt'; t = set(open(q)) if os.path.exists(q) else None; log('compare', f, 'no stored list' if t is None else 'equal' if s == t else f'{len(s - t)} lines only here, {len(t - s)} only in the stored list')
    log('AUDIT COMPLETE' if not U and len(set(b)) == 1 else 'AUDIT: not all decided')


if __name__ == '__main__': main()
