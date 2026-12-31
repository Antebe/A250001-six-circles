"""make_table.py: the tables drawings_<n>.txt from the files in as-found/ (the drawings as the search programs wrote them).

For each arrangement the drawing is scaled so that it fits into a square of side S and all centres and radii are rounded to whole numbers; the smallest S of the list
SIDES for which the rounded circles still have the right crossing pattern is taken.  Then the picture is moved so that it touches both coordinate axes from inside.
The decision "still the right pattern" is made by the exact program check/first/verify_int.cpp; the table is checked again, by two programs, in the complete check.
This program is not needed to check anything.  It documents where the numbers in the tables come from.

usage: make_table.py N OUT [JOBS]     (after sh check/setup.sh)"""
import glob, lzma, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__)); WORK = os.path.join(HERE, '..', 'check', 'work')
SIDES = [round(10 * 1.25 ** k) for k in range(53)] + [10 ** k for k in range(7, 100)]      # 10, 12, 16, 20, 24, ... about 10^6, then powers of ten


def candidates(n):
    """{arrangement: list of drawings}; a drawing is a list of 3 n exact numbers x, y, r, ..."""
    C = {}
    for f in sorted(glob.glob(f'{HERE}/as-found/wit_{n}*.txt*')) + (sorted(glob.glob(f'{HERE}/as-found/witint_{n}.txt'))):
        integers = 'witint' in f
        with (lzma.open(f, 'rt') if f.endswith('.xz') else open(f)) as g:
            for l in g:
                p = l.split()
                if p: C.setdefault(int(p[0]), []).append([int(v) for v in p[1:]] if integers else [float(v) for v in p[1:]])
    return C


def rounded(D, S):
    """the drawing D in a square of side S, whole numbers; None if a radius vanishes"""
    x, y, r = D[0::3], D[1::3], D[2::3]; exact = isinstance(D[0], int)
    if min(r) <= 0: return None
    x0, y0 = min(a - c for a, c in zip(x, r)), min(b - c for b, c in zip(y, r)); size = max(max(a + c for a, c in zip(x, r)) - x0, max(b + c for b, c in zip(y, r)) - y0)
    q = Fraction(S, size) if exact else S / size
    X, Y, R = [round((a - x0) * q) for a in x], [round((b - y0) * q) for b in y], [round(c * q) for c in r]
    if min(R) <= 0: return None
    x0, y0 = min(a - c for a, c in zip(X, R)), min(b - c for b, c in zip(Y, R))
    return [v for a, b, c in zip(X, Y, R) for v in (a - x0, b - y0, c)]


def verified(n, L, jobs):
    """the arrangements of L = [(arrangement, circles)] whose circles have the right pattern (exact)"""
    def run(part):
        with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as g: g.writelines(f"{i} {' '.join(map(str, c))}\n" for i, c in part)
        out = subprocess.run(['bin/verify_int', str(n), g.name], capture_output=True, text=True, check=True, cwd=WORK).stdout; os.remove(g.name); return {int(v) for v in out.split()}
    if not L: return set()
    k = max(1, -(-len(L) // jobs)); parts = [L[i:i + k] for i in range(0, len(L), k)]
    with ThreadPoolExecutor(jobs) as ex: return set().union(*ex.map(run, parts))


def main():
    n = int(sys.argv[1]); out = sys.argv[2]; jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    C = candidates(n); done = {}; print(len(C), 'arrangements with drawings,', sum(map(len, C.values())), 'drawings', flush=True)
    for S in SIDES:
        for t in range(max(map(len, C.values()))):
            L = [(i, rounded(c[t], S)) for i, c in C.items() if i not in done and t < len(c)]; L = [(i, c) for i, c in L if c]
            if not L: continue
            good = verified(n, L, jobs); done.update((i, c) for i, c in L if i in good)
        print(f'side {S}: {len(done)} of {len(C)} done', flush=True)
        if len(done) == len(C): break
    with open(out, 'w') as g: g.writelines(f"{i} {' '.join(map(str, done[i]))}\n" for i in sorted(done))
    left = sorted(set(C) - set(done)); print('without a rounded drawing:', left)


if __name__ == '__main__': main()
