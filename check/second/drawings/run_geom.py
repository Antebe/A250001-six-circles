import sys, glob, os
from multiprocessing import Pool
import geom

DATA = '/tmp/six-circles/six-circle-arrangements/data'

def work(args):
    kind, src, lineno, line = args
    f = line.split()
    idx = int(f[0]); vals = f[1:]
    n = len(vals) // 3
    tries = []
    if kind == 'int':
        tries.append(('int', [int(v) for v in vals]))
    else:
        tries.append(('exact', geom.ints_exact(vals)))
        tries.append(('r40', geom.ints_rounded(vals, 40)))
        tries.append(('r60', geom.ints_rounded(vals, 60)))
    res = []
    for name, iv in tries:
        circ = [(iv[3 * k], iv[3 * k + 1], iv[3 * k + 2]) for k in range(n)]
        o, why = geom.seqs(circ)
        res.append(f'{idx};{n};{src}:{lineno};{name};' + (geom.fmt(o) if o is not None else 'FAIL ' + why))
    return res

if __name__ == '__main__':
    n = sys.argv[1]; out = sys.argv[2]
    jobs = []
    files = sorted(glob.glob(f'{DATA}/wit_{n}*.txt'))
    for fn in files:
        for k, line in enumerate(open(fn)):
            if line.strip(): jobs.append(('float', os.path.basename(fn), k, line))
    if n == '6':
        for k, line in enumerate(open(f'{DATA}/witint_6.txt')):
            if line.strip(): jobs.append(('int', 'witint_6.txt', k, line))
    print(len(jobs), 'records', file=sys.stderr)
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 10) as p, open(out, 'w') as fo:
        for res in p.imap(work, jobs, chunksize=500):
            for r in res: fo.write(r + '\n')
