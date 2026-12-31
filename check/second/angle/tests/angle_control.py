"""angle_control.py: the inequalities for the angles of triples (tools/ineq.cpp) at the true angles of real drawings; every one has to hold.
usage: angle_control.py SEED N SEQ      N drawings of the table;  SEQ: the file seq_6.txt that the step 'drawings' of ../../run.sh writes"""
import math, os, random, subprocess, sys
SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; sys.path.insert(0, SIX + '/check/second/drawings'); import run_geom
random.seed(int(sys.argv[1])); N = int(sys.argv[2]); table = run_geom.table(6); inp = []; circles = []
for k, l in enumerate(random.sample(open(sys.argv[3]).readlines(), N)):
    idx, n, src, name, seq = l.rstrip('\n').split(';'); v = [float(x) for x in table[int(src.split(':')[1])].split()[1:]]
    circles.append([(v[3 * i], v[3 * i + 1], v[3 * i + 2]) for i in range(6)]); inp.append(f'{k};6;{seq}')
out = subprocess.run([SIX + '/check/work/bin/ineq', 'seqs'], input='\n'.join(inp) + '\n', capture_output=True, text=True).stdout.split('\n')
cur = None; rows = violated = 0; least = 1e9; kinds = {}
for l in out:
    f = l.split()
    if not f or f[0] == 'P': continue
    if f[0] == 'A': cur = circles[int(f[1])]; continue
    val = float(f[1])
    for t in range(2, len(f), 3):
        i, j, c = int(f[t]), int(f[t + 1]), int(f[t + 2]); (xi, yi, ri), (xj, yj, rj) = cur[i], cur[j]; d2 = (xi - xj) ** 2 + (yi - yj) ** 2
        val += c * (1 - math.acos(max(-1.0, min(1.0, (ri * ri + rj * rj - d2) / (2 * ri * rj)))) / math.pi)
    rows += 1; least = min(least, val); kinds[f[0]] = kinds.get(f[0], 0) + 1; violated += val <= 0
print('drawings', N, 'inequalities', rows, kinds, 'smallest value', least, 'violated', violated); sys.exit(violated > 0)
