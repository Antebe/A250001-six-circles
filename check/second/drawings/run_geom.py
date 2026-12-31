"""run_geom.py: the drawings of the table drawings/drawings_<N>.txt -> for every circle the cyclic order of its crossings (exact numbers and ball arithmetic, see ../tools/geom.py).
usage: run_geom.py N OUT [JOBS (4)]        one line for each line of the table:  arrangement;N;table:line;int;order on circle 0|order on circle 1|...    (or FAIL and the reason)
The next program ('tool seqs') makes the map from these orders and compares it with the list."""
import lzma, os, sys
from multiprocessing import Pool
SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; sys.path.insert(0, SIX + '/check/second/tools')
import geom


def table(n):
    f = f'{SIX}/drawings/drawings_{n}.txt'
    with (open(f) if os.path.exists(f) else lzma.open(f + '.xz', 'rt')) as g: return g.read().splitlines()


def work(args):
    k, line = args; f = line.split(); v = [int(x) for x in f[1:]]; n = len(v) // 3; assert len(v) == 3 * n
    o, why = geom.seqs([(v[3 * i], v[3 * i + 1], v[3 * i + 2]) for i in range(n)])
    return f'{f[0]};{n};table:{k};int;' + (geom.fmt(o) if o is not None else 'FAIL ' + why)


if __name__ == '__main__':
    n = int(sys.argv[1]); L = table(n); print(len(L), 'drawings', file=sys.stderr)
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 4) as p, open(sys.argv[2], 'w') as g:
        for r in p.imap(work, enumerate(L), chunksize=500): g.write(r + '\n')
