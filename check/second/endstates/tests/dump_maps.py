"""dump_maps.py -- writes data/maps.json (labelled arrangements of the maps that the end states refer to) and data/states.json (the states).
The labelling is defined by the repository's program angdump4 (it is part of the statement of the certificates); the result is compared with
the arrangement of the same index in data/arr_6.txt with the canonical form of ../../tools/tool.cpp.  The states of touchpt are read from the
certificate files, those of fivept from the table STATES in fivept.py (copied here by hand)."""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
import subprocess, json, gzip, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
USED = [0, 3, 5, 6, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 33, 44, 63, 95, 112, 120, 128, 145, 158, 165]; UNUSED = [8, 126, 154, 164]
FIVE = {98346: ('+++--+--++++-++', '012:110000 023:111000 135:111000 145:111000 345:111111'),
        279344: ('+++---+--++++++', '012:110000 024:111000 045:111010 123:110100 135:111101'),
        305384: ('+++---+--+-++-+', '012:110000 024:111000 035:011110 134:110100 234:101100'),
        233621: ('++++--+---+++++', '012:110000 034:011110 135:101100 234:111100 245:101110'),
        107525: ('+++++-++---++++', '012:110000 034:111000 124:111000 145:101110 235:111110')}
st = {}
for i, (k, Z) in FIVE.items(): st[f'five{i}'] = {'map': i, 'key': k, 'Z': [[list(map(int, z.split(':')[0])), list(map(int, z.split(':')[1]))] for z in Z.split()], 'W': []}
for n in USED + UNUSED:
    d = json.load(gzip.open(f'{SIX}/proofs/keyflow/touchpt/{n}.json.gz')); st[f'touch{n}'] = {k: d[k] for k in ('map', 'key', 'Z', 'W')}
ids = sorted({s['map'] for s in st.values()})
r = subprocess.run(['./angdump4', '6'], input=''.join(f'{i}\n' for i in ids), capture_output=True, text=True, check=True, cwd=SIX + '/check/work').stdout
out = {}; cur = None
for l in r.splitlines():
    p = l.split()
    if not p: continue
    if p[0] == 'A': cur = int(p[1]); C, T, X, S = {}, {}, {}, {}
    elif p[0] == 'C': C[int(p[1])] = [int(v) for v in p[2:]]
    elif p[0] == 'T': T[int(p[1]), int(p[2])] = int(p[4])
    elif p[0] == 'X': X[int(p[1])] = {int(p[2]), int(p[3])}
    elif p[0] == 'S': S[int(p[1]), int(p[2])] = int(p[3])
    elif p[0] == 'E':
        cyc = {c: [[v, (X[v] - {c}).pop(), T[v, c]] for v in L] for c, L in C.items()}; ins = {}
        for c in cyc:
            for d in range(6):
                if d != c and not any(o == d for _, o, _ in cyc[c]):
                    z = {S[v, d] for v in C[c]}; assert len(z) == 1; ins[f'{c},{d}'] = z.pop()
        out[cur] = {'cyc': cyc, 'inside': ins}
assert sorted(out) == ids
json.dump(out, open(SIX + '/check/second/endstates/data/maps.json', 'w')); json.dump(st, open(SIX + '/check/second/endstates/data/states.json', 'w'), indent=0)
# comparison with arr_6.txt
lines = open(SIX + '/check/work/data/arr_6.txt').read().split(); tool = SIX + '/check/work/bin/tool'
a = subprocess.run([tool, 'codes', '/dev/stdin', '6'], input=''.join(lines[i] + '\n' for i in ids), capture_output=True, text=True, check=True).stdout.splitlines()
seq = lambda m: '|'.join(' '.join(f'{d}{"E" if e else "L"}' for _, d, e in m['cyc'][c]) for c in range(6))
b = subprocess.run([tool, 'seqs', '/dev/stdin'], input=''.join(f'{k};6;x;y;{seq(out[i])}\n' for k, i in enumerate(ids)), capture_output=True, text=True, check=True).stdout.splitlines()
ok = [x.split()[0] == y.split(';')[-1] for x, y in zip(a, b)]
print(len(ids), 'maps,', sum(ok), 'agree with arr_6.txt;', len(st), 'states'); assert all(ok)
