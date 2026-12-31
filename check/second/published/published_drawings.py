#!/usr/bin/env python3
"""The circles that Felsner and Scheucher publish, read with the programs of this folder (geom.py: exact integers and ball arithmetic).  Which arrangements are they, and does this agree with the lists of
the repository?   usage: published_drawings.py DIR DATA MY_UNDRAWN.txt WORKDIR      DIR: arr4_8_of_8.txt arr5_277_of_278.txt bicon_5_all.txt arr6_digonfree_2128_of_2131.txt
(https://www3.math.tu-berlin.de/diskremath/pseudocircles/?show=circles;  lines (graph, [((x, y), r), ...]), the sign of r has no meaning)
Result of 29 December 2026: no contradiction.  Their file for five circles with a 2-connected graph has 833 drawings for 834 drawable arrangements;  the missing one is 353, for example the circles (x, y, r) =
(11, 4, 9) (12, 6, 9) (8, 7, 13) (0, 13, 5) (10, 0, 13)."""
import sys, os, ast, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'tools')); import geom
TOOL = os.environ.get('TOOL', os.path.join(HERE, '..', '..', 'work', 'bin', 'tool')); src, data, und, wd = sys.argv[1:5]; os.makedirs(wd, exist_ok=True)


def tool(mode, fn, *a):
    return subprocess.run([TOOL, mode, fn, *a], capture_output=True, text=True, check=True).stdout.splitlines()


def digonfree(l):
    e = [4 * (ord(l[k]) - 48) + ord(l[k + 1]) - 48 for k in range(0, len(l), 2)]; f = lambda d: (e[d] & ~3) | ((e[d] + 3) & 3); return all(f(f(d)) != d for d in range(len(e)))


def crossing(l):
    """the pairs of curves that cross"""
    e = [4 * (ord(l[k]) - 48) + ord(l[k + 1]) - 48 for k in range(0, len(l), 2)]; c = [-1] * len(e); n = 0
    for d in range(len(e)):
        if c[d] < 0:
            x = d
            while c[x] < 0: c[x] = n; c[e[x]] = n; x = e[x] ^ 2       # along the arc, then straight on
            n += 1
    return n, {frozenset((c[4 * v], c[4 * v + 1])) for v in range(len(e) // 4)}


def twoconnected(l):
    n, P = crossing(l)
    for r in range(n):                                               # without the curve r the graph must be connected
        V = set(range(n)) - {r}; S = {min(V)}
        while True:
            T = {b for p in P if r not in p for a, b in (tuple(p), tuple(p)[::-1]) if a in S} - S
            if not T: break
            S |= T
        if S != V: return False
    return True


undrawn = {6: {int(l.split()[0]) for l in open(und)}, 5: {331, 356, 487, 648}, 4: set()}
for f, n in (('arr4_8_of_8.txt', 4), ('arr5_277_of_278.txt', 5), ('bicon_5_all.txt', 5), ('arr6_digonfree_2128_of_2131.txt', 6)):
    codes = open(f'{data}/arr_{n}.txt').read().split(); pos = {l.split()[0]: i for i, l in enumerate(tool('codes', f'{data}/arr_{n}.txt', str(n)))}; bad = none = 0; lines = [l for l in open(f'{src}/{f}') if l.strip()]
    with open(f'{wd}/{f}.seq', 'w') as g:
        for k, l in enumerate(lines):
            circles = ast.literal_eval(l.strip())[1]
            if circles is None: none += 1; continue                  # they list the graph without circles
            o, why = geom.seqs([(int(x), int(y), abs(int(r))) for (x, y), r in circles])
            if o is None: bad += 1; print('   line', k, 'is not an arrangement:', why)
            else: g.write(f'{k};{n};{f};int;{geom.fmt(o)}\n')
    S = {pos[l.rstrip().split(';')[-1]] for l in tool('seqs', f'{wd}/{f}.seq')}
    print(f'{f}: {len(lines)} lines, {none} without circles, {bad} refused, {len(S)} different arrangements, of them in the list of undrawable ones: {len(S & undrawn[n])}')
    # the class for which they say that the other arrangements have no drawing:  the graph of the crossing pairs is 2-connected, or every two curves cross (and for six curves no face is a digon)
    full = {i for i, c in enumerate(codes) if (twoconnected(c) if f.startswith('bicon') else len(c) == 8 * n * (n - 1) and (n < 6 or digonfree(c)))}
    print(f'   the class has {len(full)} arrangements, {len(full & S)} with a published drawing; undrawable by the repository: {sorted(full & undrawn[n])}; drawable by the repository, no published drawing: {sorted(full - S - undrawn[n])};',
          f'contradictions: {len(S & undrawn[n]) + len(S - full)}')
