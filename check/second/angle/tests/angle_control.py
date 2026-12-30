"""Control of my angle inequalities on real drawings: every inequality must hold for the true angles."""
import sys, math, subprocess, random
D = '/tmp/six-circles/six-circle-arrangements/data'
random.seed(int(sys.argv[1])); NS = int(sys.argv[2])
lines = [l for l in open('seq_6_float.txt') if ';exact;' in l]
samp = random.sample(lines, NS)
cache = {}
inp = []; circs = []
for k, l in enumerate(samp):
    idx, n, src, name, seq = l.rstrip('\n').split(';')
    fn, ln = src.split(':')
    if fn not in cache: cache[fn] = open(f'{D}/{fn}').read().split('\n')
    v = [float(x) for x in cache[fn][int(ln)].split()[1:]]
    circs.append([(v[3 * i], v[3 * i + 1], v[3 * i + 2]) for i in range(6)])
    inp.append(f'{k};6;{seq}')
out = subprocess.run(['./ineq', 'seqs'], input='\n'.join(inp) + '\n', capture_output=True, text=True).stdout.split('\n')
cur = None; nin = 0; worst = 1e9; viol = 0; kinds = {}
for l in out:
    f = l.split()
    if not f: continue
    if f[0] == 'A': cur = circs[int(f[1])]; continue
    val = float(f[1])
    for t in range(2, len(f), 3):
        i, j, c = int(f[t]), int(f[t + 1]), int(f[t + 2])
        (xi, yi, ri), (xj, yj, rj) = cur[i], cur[j]
        d2 = (xi - xj) ** 2 + (yi - yj) ** 2
        psi = math.acos(max(-1.0, min(1.0, (ri * ri + rj * rj - d2) / (2 * ri * rj))))
        val += c * (1 - psi / math.pi)
    nin += 1; worst = min(worst, val); kinds[f[0]] = kinds.get(f[0], 0) + 1
    if val <= 0: viol += 1
print('drawings', NS, 'inequalities', nin, kinds, 'violated', viol, 'smallest value', worst)
