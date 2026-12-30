#!/usr/bin/env python3
"""The 4 + 11 arrangements of five and six pseudocircles for which Felsner and Scheucher prove that they have no drawing with circles: are they among the excluded ones here?
usage: published_undrawable.py DIR DATA MY_UNDRAWN.txt WORKDIR       DIR: the files *.mod2s6 of https://www3.math.tu-berlin.de/diskremath/pseudocircles/?show=nomorecircles   (standard library only)"""
import sys, os, glob, subprocess
from compare_fs import rebuild, TOOL
src, data, und, wd = sys.argv[1:5]; os.makedirs(wd, exist_ok=True); undrawn = {6: {int(l.split()[0]) for l in open(und)}, 5: {331, 356, 487, 648}}; good = 0; seen = set()
F = {f: rebuild(open(f).readline()) for f in sorted(glob.glob(src + '/*.mod2s6'))}
for n in (5, 6):
    canon = lambda fn: [l.split()[0] for l in subprocess.run([TOOL, 'codes', fn, str(n)], capture_output=True, text=True, check=True).stdout.splitlines()]
    pos = {h: i for i, h in enumerate(canon(f'{data}/arr_{n}.txt'))}; G = [f for f in F if os.path.basename(f).startswith(f'n{n}_')]; fn = f'{wd}/und_{n}.txt'; open(fn, 'w').write(''.join(F[f] + '\n' for f in G))
    for f, h in zip(G, canon(fn)): i = pos[h]; ok = i in undrawn[n]; good += ok; seen.add((n, i)); print(f'{os.path.basename(f):50s} n = {n}  index {i:6d}  excluded here: {ok}')
print(f'{good} of {len(F)} published undrawable arrangements are excluded here; {len(seen)} different')
