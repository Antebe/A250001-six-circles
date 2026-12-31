"""audit.py: the whole result again from the inputs, with the first set of programs and without any stored list of results.

Inputs: the drawings (drawings/), the certificates (proofs/) and the programs.  Everything else is made again in the folder check/work/first/run: the arrangements (enum), their automorphisms (autos),
the drawn ones (verify_int for the tables, verify for the files in drawings/as-found), the excluded ones (inherit, one exact checker per class of certificates, flow), the undecided ones and the bounds
(status.py, count.py).  No stored list is read before the comparison at the end; the ids of a class are the names of its certificate files.
Order of the proofs:  stage 1 = five circles, inherit, angle, lorentz, hyp, qlp, prod, collapse, tangent and the flow rules after them;  stage 2 = keyflow, whose files may cite maps without a drawing:
keyverify.py accepts a citation only if the map was excluded in stage 1;  then the flow rules again.  So no proof depends on itself.
usage: sh check/first/run.sh [JOBS (8)] [MEMORY in GB (12)]        a second call goes on where the first one stopped;  the log is check/work/first/audit.log
One certificate (prod 100854) needs about 21 GB of memory; with less the computer has to swap."""
import sys, os, csv, glob, gzip, json, lzma, re, subprocess, threading, time, hashlib
JOBS = int(sys.argv[1]) if len(sys.argv) > 1 else 8; MEM = float(sys.argv[2]) if len(sys.argv) > 2 else 12
SRC = os.path.dirname(os.path.abspath(__file__)); SIX = os.path.dirname(os.path.dirname(SRC)); PROOFS = SIX + '/proofs'; DRAW = SIX + '/drawings'; WORK = SIX + '/check/work'; RUN = WORK + '/first'; PY = f'"{sys.executable}" -B'
KNOWN = {3: 3, 4: 21, 5: 984, 6: 609423}      # connected arrangements of 3 .. 6 pseudocircles on the sphere (Felsner, Scheucher)
PLANE = {1: 1, 2: 3, 3: 14, 4: 173, 5: 16951}                                              # OEIS A250001
CLASS = {c: (f'{PROOFS}/{c}', p) for c, p in (('qlp', 'qverify.py'), ('prod', 'prodverify.py'), ('collapse', 'colverify.py'), ('tangent', 'tanverify.py'), ('keyflow', 'keyverify.py'))}
os.makedirs(RUN + '/run/data', exist_ok=True); os.chdir(RUN + '/run'); os.makedirs('out', exist_ok=True); LOCK = threading.Lock()


def log(*a):
    s = time.strftime('%d %b %H:%M:%S ') + ' '.join(map(str, a))
    with LOCK: print(s, flush=True); open(RUN + '/audit.log', 'a').write(s + '\n')


def fail(s): log('AUDIT FAILED:', s); sys.exit(1)


def sh(c, **k): return subprocess.run(['bash', '-c', 'set -o pipefail; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1; ' + c], capture_output=True, text=True, **k)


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
    for t in ('enum', 'autos', 'inherit', 'flow', 'verify', 'verify_int', 'angdump3', 'angdump4'):
        if not os.path.exists(f'{WORK}/bin/{t}'): fail(f'{t} is missing: sh check/setup.sh')
        if not os.path.lexists(t): os.symlink(f'{WORK}/bin/{t}', t)
    for n in (3, 4, 5, 6):
        if not os.path.exists(f'data/drawings_{n}.txt'):
            f = f'{DRAW}/drawings_{n}.txt'; open(f'data/drawings_{n}.txt', 'w').write(open(f).read() if os.path.exists(f) else lzma.open(f + '.xz', 'rt').read())
    for f in glob.glob(DRAW + '/as-found/wit*'):
        g = 'data/' + os.path.basename(f).removesuffix('.xz')
        if not os.path.exists(g): open(g, 'w').write(lzma.open(f, 'rt').read() if f.endswith('.xz') else open(f).read())


def enumeration():
    open('data/arr_2.txt', 'w').write('1013121100030201\n'); once('data/aut_2.txt', './autos 2')                 # two circles that cross
    for n in range(3, 7):
        if not os.path.exists(f'data/arr_{n}.done'): need(f'env -u OMP_NUM_THREADS ./enum {n}'); open(f'data/arr_{n}.done', 'w')
        m = sum(1 for _ in open(f'data/arr_{n}.txt')); once(f'data/aut_{n}.txt', f'./autos {n}')
        if m != KNOWN[n]: fail(f'{m} arrangements of {n} pseudocircles')
        log(f'{n} pseudocircles: {m} connected arrangements on the sphere, sha256', hashlib.sha256(open(f'data/arr_{n}.txt', 'rb').read()).hexdigest()[:16])


def lorentz(n, I): return need(f'./angdump3 {n} | {PY} "{SRC}/lbfp_check.py"', input=''.join(f'{i}\n' for i in I)).stdout


def small():
    """the arrangements of up to five circles:  drawings for all but four, a certificate for these four, the known numbers"""
    for n in (3, 4, 5): once(f'data/verified_{n}.txt', f'./verify_int {n} data/drawings_{n}.txt'); once(f'out/as_found_{n}.txt', f'./verify {n} data/wit_{n}.txt')
    bad = set(range(984)) - ids('data/verified_5.txt', 0); r = lorentz(5, sorted(bad))
    if any(ids(f'data/verified_{n}.txt', 0) != ids(f'out/as_found_{n}.txt', 0) for n in (3, 4, 5)): fail('the tables and the files in as-found do not agree')
    if any(len(ids(f'data/verified_{n}.txt', 0)) != KNOWN[n] for n in (3, 4)) or len(re.findall(r'^\d+ OK', r, re.M)) != len(bad): fail('five circles: ' + r)
    open('data/nonreal_5.txt', 'w').writelines(f'5 {i}\n' for i in sorted(bad)); r = need(f'{PY} "{SRC}/count.py" 5 data/nonreal_5.txt').stdout; v = [int(x) for x in re.findall(r'TOTAL \(mirror-identified\)=(\d+)', r)]
    log('five circles: without a drawing', sorted(bad), 'numbers of arrangements in the plane', v)
    if v[-len(PLANE):] != list(PLANE.values()): fail('the known numbers ' + r[-500:])


def drawings():
    L = open('data/drawings_6.txt').readlines(); k = -(-len(L) // (4 * JOBS)); P = []                                        # the table: whole numbers, one line for each arrangement
    for t in range(0, len(L), k): f = f'out/table.{t // k}'; open(f, 'w').writelines(L[t:t + k]); P.append(f)
    pool([(f, .3, lambda f=f: once(f + '.ok', f'./verify_int 6 {f}')) for f in P]); R = set().union(*(ids(f + '.ok', 0) for f in P)); open('data/verified_6.txt', 'w').writelines(f'{i}\n' for i in sorted(R))
    log('six circles: with a verified drawing', len(R), 'lines of the table', len(L))
    w = ' '.join(sorted(f for f in glob.glob('data/wit_6*.txt'))); once('out/verified_a.txt', f'env -u OMP_NUM_THREADS ./verify 6 {w}'); once('out/verified_b.txt', './verify_int 6 data/witint_6.txt')      # the files in as-found
    A = ids('out/verified_a.txt', 0) | ids('out/verified_b.txt', 0); log('the same from the files in as-found:', len(A), 'equal' if A == R else 'DIFFERENT')
    if A != R or len(L) != len(R): fail('drawings')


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
    t = time.time(); r = sh(f'NCW={"1/4,1,4" if c == "qlp" else "1"} {PY} "{SRC}/{CLASS[c][1]}"', input=f'{i}\n'); ok = r.stdout == f'6 {i} {c}\n'; log(c, i, 'OK' if ok else 'NOT VERIFIED ' + r.stderr[-300:], f'{time.time() - t:.0f}s')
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
    need('env -u OMP_NUM_THREADS EDGEPIN=1 EDGEPIVOT=1 PIVOT=1 ./flow'); r = need(f'{PY} "{SRC}/status.py"').stdout; log(re.sub(r'\s*\n', ' | ', r)[:1200]); return ids('data/undecided_6.txt', 0), r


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
    P = PROOFS + '/angle/angle_6.jsonl.gz'; A = [json.loads(l)['id'] for l in gzip.open(P, 'rt')]
    put('data/angle_nonreal_6.txt', packed('angle', A, lambda I: need(f'./angdump3 6 | PACKED="{P}" {PY} "{SRC}/check_cert.py"', input=''.join(f'{i}\n' for i in I)).stdout), 'angle')
    put('data/lorentz_nonreal_6.txt', packed('lorentz', [int(f[2:].split('.')[0]) for f in os.listdir(PROOFS + '/lorentz') if f.startswith('6_')], lambda I: lorentz(6, I)), 'lorentz')
    once('data/hyp_nonreal_6.txt', f'{PY} "{SRC}/hyp_cert.py" check < "{PROOFS}/hyp/hyp_cert_6.txt"'); log('hyp:', len(ids('data/hyp_nonreal_6.txt')), 'of', sum(l.startswith('H ') for l in open(PROOFS + '/hyp/hyp_cert_6.txt')))
    pool([t for c in ('qlp', 'prod', 'collapse', 'tangent') for t in tasks(c)]); aux = {c: collect(c) for c in ('qlp', 'prod', 'collapse', 'tangent')}
    U, _ = state(aux); K = set(files(CLASS['keyflow'][0])); log('stage 1:', len(U), 'undecided;', len(U - K), 'of them without a file of the class keyflow')
    pool(tasks('keyflow')); aux['keyflow'] = collect('keyflow'); U, r = state(aux); log('stage 2:', len(U), 'undecided', sorted(U)[:20])
    b = [int(x) for x in re.findall(r'TOTAL \(mirror-identified\)=(\d+)', r)]; log('RESULT:', len(U), 'undecided, bounds', b)
    control()
    index = {}                                                                                                               # only now the stored lists are read
    for r in csv.DictReader(open(PROOFS + '/index.csv')): index.setdefault(r['class'], set()).add(int(r['arrangement']))
    here = {'inherit': ids('data/inherit_6.txt'), 'flow': ids('data/flow_nonreal_6.txt'), **{c: ids(f'data/{c}_nonreal_6.txt') for c in ('angle', 'lorentz', 'hyp')}, **aux}; same = set(here) == set(index)
    for c in here: same &= here[c] == index.get(c); log('compare with proofs/index.csv:', c, len(here[c]), 'equal' if here[c] == index.get(c) else 'DIFFERENT')
    for n in range(2, 7):
        q = f'{SIX}/arrangements/arr_{n}.txt'; t = open(q).read() if os.path.exists(q) else lzma.open(q + '.xz', 'rt').read(); e = open(f'data/arr_{n}.txt').read() == t; same &= e; log(f'compare with arrangements/arr_{n}.txt:', 'equal' if e else 'DIFFERENT')
    ok = not U and len(set(b)) == 1 and same; log(f'AUDIT COMPLETE: a(6) = {b[0]}' if ok else 'AUDIT: not all decided, or a stored list differs'); sys.exit(not ok)


if __name__ == '__main__': main()
