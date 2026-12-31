"""damage.py: negative control for both sets of checkers.  Certificates with one random change, and certificates offered for another, drawable arrangement, have to be refused.
  num    one number of the file (or a sign, or the name of a row) is changed
  del    one element of a list is left out
  move   the certificate of an excluded arrangement is offered for a drawable arrangement that comes from it by one event of a motion
An accepted change is printed in full.  It has to be looked at: some changes do no harm, for instance a larger multiplier for a non-negative term that the proof does not need.
An accepted 'move' would show an error in a checker or in a lemma.
usage: sh check/setup.sh ; check/work/python check/damage.py first|second [N (10)] [SEED (1)] [JOBS (4)] [CLASS ...]       N changes of each kind for each class, small files only"""
import concurrent.futures as F, gzip, json, os, random, re, shutil, subprocess, sys, tempfile
SIX = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); W = SIX + '/check/work'; P = SIX + '/proofs'; ONE = SIX + '/check/first/'; TWO = SIX + '/check/second/'; PY = [sys.executable, '-B']
SET = sys.argv[1]; N, SEED, JOBS = (int(sys.argv[k]) if len(sys.argv) > k else d for k, d in ((2, 10), (3, 1), (4, 4))); CLASSES = sys.argv[5:] or ['angle', 'hyp', 'lorentz', 'qlp', 'prod', 'tangent', 'collapse', 'node', 'keyflow']
assert SET in ('first', 'second'); rnd = random.Random(SEED); drawn = {int(l) for l in open(W + '/data/verified_6.txt')}; TMP = tempfile.mkdtemp(prefix='damage')


def spots(x, path=()):
    """all places of a number and of a list element"""
    if isinstance(x, dict):
        for k, v in x.items():
            if k not in ('id', 'N', 'nlam', 'nrows', 'class', 'vsplit', 'chi', 'map'): yield from spots(v, path + (k,))
    elif isinstance(x, list):
        yield path, 'list', len(x)
        for k, v in enumerate(x): yield from spots(v, path + (k,))
    else: yield path, 'leaf', x


def change(v, r):
    if isinstance(v, bool): return not v
    if isinstance(v, int): return v + r.choice((1, -1))
    if isinstance(v, str):
        if v.lstrip('-').isdigit(): return str(int(v) + r.choice((1, -1)))
        if re.fullmatch(r'-?\d+/\d+', v): a, b = v.split('/'); return f'{int(a) + 1}/{b}'
        if v and set(v) <= set('+-'): i = r.randrange(len(v)); return v[:i] + ('-' if v[i] == '+' else '+') + v[i + 1:]
        return r.choice([w for w in ('L', 's', 'P', 'Q2', 'eps', 'ray', 'I', 'B', 'tan') if w != v])


def damaged(D, kind, seed):
    """a copy with one change, and its description; first the shape of the place is drawn, so that rare fields come up as often as the multipliers"""
    r = random.Random(seed); D = json.loads(json.dumps(D)); G = {}
    for p, t, v in spots(D):
        if (t == 'list') == (kind == 'del') and (t != 'list' or v): G.setdefault(tuple(k if isinstance(k, str) else (k if len(p) - i < 2 and kind == 'num' else '*') for i, k in enumerate(p)), []).append((p, v))
    p, v = r.choice(G[r.choice(sorted(G, key=str))]); x = D
    if kind == 'del':
        for k in p: x = x[k]
        k = r.randrange(len(x)); old = x.pop(k); return D, f'{p}[{k}] left out: {str(old)[:80]}'
    for k in p[:-1]: x = x[k]
    x[p[-1]] = change(v, r); return D, f'{p}: {str(v)[:40]} -> {str(x[p[-1]])[:40]}'


def run(c, inp='', cwd=W, **env): r = subprocess.run(c, input=inp, capture_output=True, text=True, cwd=cwd, env=dict(os.environ, OMP_NUM_THREADS='1', **env)); return r.stdout + r.stderr


# ---- the answer of a checker for the arrangement i with the certificate D (name: the file name); T: an empty folder
def store(D, T, name):
    with gzip.open(f'{T}/{name}', 'wt') as g: json.dump(D, g)


def hyp_text(D, i): return f"H {i} {len(D['lines'])}\n" + ''.join(' '.join(w for x in l for w in ([':'.join(map(str, t)) if isinstance(t, list) else str(t) for t in x] if isinstance(x, list) else [str(x)])) + '\n' for l in D['lines']) + 'E\n'


def answer(c, i, D, name, T):
    if c == 'hyp':
        open(T + '/h.txt', 'w').write(hyp_text(D, i))
        if SET == 'first': return re.search(rf'(?m)^6 {i}\b', run(PY + [ONE + 'hyp_cert.py', 'check'], hyp_text(D, i))) is not None
        return '-> VERIFIED' in run(PY + [TWO + 'hyp/hyp_check.py', 'certs', T + '/h.txt'])
    if c == 'angle':
        if SET == 'first': D['id'] = i; open(T + '/a.gz', 'wb').write(gzip.compress((json.dumps(D) + '\n').encode())); return f'{i} OK' in run(PY + [ONE + 'check_cert.py'], run(['./angdump3', '6'], f'{i}\n'), PACKED=T + '/a.gz')
        open(T + '/i', 'w').write(f'{i}\n'); open(T + '/q', 'w').write(run([W + '/bin/ineq', 'codes', W + '/data/arr_6.txt', T + '/i'])); json.dump({str(i): D['y']}, open(T + '/c.json', 'w')); return 'correct: 1 of 1' in run(PY + [TWO + 'angle/verify_angles.py', T + '/q', T + '/c.json'])
    if c == 'node': shutil.copytree(P + '/keyflow', T, dirs_exist_ok=True); store(D, T + '/nodes', name)
    elif c == 'keyflow': shutil.copytree(P + '/keyflow', T, dirs_exist_ok=True); store(D, T, name)
    else: store(D, T, name)
    if SET == 'first':
        if c == 'lorentz': return f'{i} OK' in run(PY + [ONE + 'lbfp_check.py'], run(['./angdump3', '6'], f'{i}\n'), CERTDIR=T)
        if c == 'node': return f'6 {USE[name]} keyflow' in run(PY + [ONE + 'keyverify.py'], f'{USE[name]}\n', CERTDIR=T, NCW='1')
        return f'6 {i} {c}' in run(PY + [ONE + {'qlp': 'qverify', 'prod': 'prodverify', 'collapse': 'colverify', 'tangent': 'tanverify', 'keyflow': 'keyverify'}[c] + '.py'], f'{i}\n', CERTDIR=T, NCW='1/4,1,4' if c == 'qlp' else '1')
    if c == 'lorentz': return f'{i} CONFIRMED' in run(PY + [TWO + 'lorentz/check.py', '6', '-1', T, str(i)])
    if c == 'qlp': run(PY + [TWO + 'qlp/repo_dump.py', T + '/dump'], f'{i} 0,1,2,3,4,5\n', NCW='1/4,1,4'); return f'{i} CONFIRMED' in run(PY + [TWO + 'qlp/mycheck.py', T + '/dump', str(i)], CERTDIR=T)
    if c == 'prod': return '"ok": true' in run(PY + [TWO + 'prod/mycheck.py', str(i)], MC_CERTDIR=T, MC_TMP=T + '/t')
    if c in ('tangent', 'collapse'): return f'{i} CONFIRMED' in run(PY + [TWO + 'tangent_collapse/' + {'tangent': 'tanchk.py', 'collapse': 'colchk.py'}[c]], f'6 {i}\n', CERTDIR=T)
    if c == 'node': return '1 of 1 confirmed' in run(PY + [TWO + 'box/boxchk.py', f'{T}/nodes/{name}'])
    if c == 'keyflow': return f'{i} OK' in run(PY + [TWO + 'keyflow/own_check.py', str(i)], KF_CERTDIR=T)


def test(a):
    c, i, name, D, kind, how = a; T = tempfile.mkdtemp(dir=TMP)
    if kind == 'move': D = json.loads(json.dumps(D).replace(f'"id": {i}', f'"id": {how}').replace(f'"map": {i}', f'"map": {how}')); what = f'certificate of {i} for the drawable arrangement {how}'; name = name and name.replace(str(i), str(how)); i = how
    elif kind == 'right': what = 'unchanged'
    else: D, what = damaged(D, kind, how)
    try: ok = answer(c, i, D, name, T)
    finally: shutil.rmtree(T, ignore_errors=True)
    return c, i, kind, ok, what


def load(c):
    """some small certificates of the class: [(arrangement, file name, contents)]"""
    if c == 'hyp':
        L = []
        for b in open(P + '/hyp/hyp_cert_6.txt').read().split('E\n'):
            b = b.strip('\n').split('\n')
            if b[0].startswith('H '): L.append((int(b[0].split()[1]), None, {'lines': [[int(w[0]), int(w[1]), [[int(t.split(':')[0]), t.split(':')[1]] for t in w[2:]]] for w in (l.split() for l in b[1:])]}))
        return L
    if c == 'angle':
        if SET == 'first': return [(A['id'], None, A) for A in rnd.sample([json.loads(l) for l in gzip.open(P + '/angle/angle_6.jsonl.gz', 'rt')], 40)]
        A = json.load(open(P + '/angle/angle_certificates.json')); return [(int(k), None, {'y': A[k]}) for k in rnd.sample(sorted(A), 40)]
    d = P + '/keyflow/nodes' if c == 'node' else f'{P}/{c}'; f = [g for g in sorted(os.listdir(d)) if g.endswith('.json.gz') and not g.startswith('5_')]
    f = [g for g in f if os.path.getsize(f'{d}/{g}') < 60000] or sorted(f, key=lambda g: os.path.getsize(f'{d}/{g}'))[:3]
    if c == 'node': f = [g for g in f if g in USE]
    return [(int(g.split('_')[1 if c == 'lorentz' else 0].split('.')[0]), g, json.load(gzip.open(f'{d}/{g}'))) for g in rnd.sample(f, min(len(f), 12))]


USE = {}                                                                         # node file -> a file of the class keyflow that uses it
for g in sorted(os.listdir(P + '/keyflow')):
    if g.endswith('.json.gz'):
        for n in json.load(gzip.open(f'{P}/keyflow/{g}'))['nodes']:
            if n['why'] == 'box': USE[f"{n['map']}_{n['key']}.json.gz"] = int(g.split('.')[0])
L = {c: load(c) for c in CLASSES}; near = {}
open(TMP + '/ids', 'w').writelines(f'{i}\n' for c in L for i, _, _ in L[c])
for l in run([W + '/bin/flow2', 'sets', W + '/data/arr_6.txt', W + '/data/arr_5.txt', TMP + '/ids']).splitlines():
    a, b = l.split(':'); near.setdefault(int(a.split()[0]), set()).update(int(x) for x in b.split() if int(x) in drawn)
jobs = [(c, *rnd.choice(L[c]), 'right', None) for c in CLASSES]
for c in CLASSES:
    for kind in ('num', 'del', 'move'):
        for _ in range(N):
            i, g, D = rnd.choice(L[c])
            if kind != 'move': jobs.append((c, i, g, D, kind, rnd.random()))
            elif c != 'node' and near.get(i): jobs.append((c, i, g, D, 'move', rnd.choice(sorted(near[i]))))
T = {}; bad = 0
with F.ThreadPoolExecutor(JOBS) as X:
    for c, i, kind, ok, what in X.map(test, jobs):
        T.setdefault((c, kind), [0, 0])[ok] += 1
        if ok and kind != 'right': print('ACCEPTED', c, i, kind, what, flush=True)
        bad += (kind == 'right' and not ok) or (kind == 'move' and ok)
        if kind == 'right' and not ok: print('REFUSED ALTHOUGH UNCHANGED', c, i, flush=True)
print(f'{SET} programs:'); print(f"{'class':10s} {'unchanged':>12s} {'num':>16s} {'del':>16s} {'move':>16s}      (refused/tested; unchanged: accepted/tested)")
for c in CLASSES: print(f'{c:10s} ' + ' '.join(f"{(T[c, k][k == 'right'] if (c, k) in T else 0):>{8 if k == 'right' else 12}d}/{sum(T.get((c, k), [0])):<3d}" for k in ('right', 'num', 'del', 'move')))
s = [sum(T[k][0] for k in T if k[1] != 'right'), sum(sum(T[k]) for k in T if k[1] != 'right')]; print(f'together {s[0]} of {s[1]} refused;', 'no drawable arrangement was excluded' if not bad else 'LOOK AT THE LINES ABOVE'); shutil.rmtree(TMP); sys.exit(bad > 0)
