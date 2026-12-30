"""My own check that the region codes stored in the Lean data are the tables of the patterns they are numbered with.
Decoder written from the description of the code only (eight characters per crossing: for each of the four darts,
counterclockwise, the crossing and the dart where its arc arrives; character = chr(48 + number)).
A table is compared up to renumbering of the circles and exchange of inside/outside (both leave 'Drawable6' unchanged)."""
import re, sys, glob, itertools
import numpy as np

ROOT = '/tmp/six-circles'
lines = open(ROOT + '/six-circle-arrangements/data/arr_6.txt').read().split('\n')

def table_of_code(code):
    V = len(code) // 8
    assert len(code) == 8 * V
    arr = {}
    for v in range(V):
        for k in range(4):
            w, j = ord(code[8 * v + 2 * k]) - 48, ord(code[8 * v + 2 * k + 1]) - 48
            assert 0 <= w < V and 0 <= j < 4
            arr[(v, k)] = (w, j)
    for d, e in arr.items():
        assert arr[e] == d and e != d                     # an arc has two ends
    # circles: go straight on at every crossing
    circ = {}
    n = 0
    for d in arr:
        if d in circ:
            continue
        x = d
        while x not in circ:
            circ[x] = n
            circ[arr[x]] = n
            w, j = arr[x]
            x = (w, (j + 2) % 4)
        n += 1
    assert n == 6, n
    for v in range(V):
        assert circ[(v, 0)] == circ[(v, 2)] != circ[(v, 1)] == circ[(v, 3)]
    # faces: the face on the left of a dart; after the arc, leave by the next dart clockwise
    face = {}
    F = 0
    for d in arr:
        if d in face:
            continue
        x = d
        while x not in face:
            face[x] = F
            w, j = arr[x]
            x = (w, (j - 1) % 4)
        F += 1
    assert F == V + 2, (F, V)
    # the two sides of an arc differ in the circle of the arc
    adj = [[] for _ in range(F)]
    for d, e in arr.items():
        adj[face[d]].append((face[e], circ[d]))
    bits = {0: 0}
    stack = [0]
    while stack:
        f = stack.pop()
        for g, c in adj[f]:
            b = bits[f] ^ (1 << c)
            if g in bits:
                assert bits[g] == b
            else:
                bits[g] = b
                stack.append(g)
    assert len(bits) == F
    return sorted(set(bits.values()))

PERMS = list(itertools.permutations(range(6)))
PT = np.zeros((720, 64), dtype=np.int64)                  # PT[p][code] = code after renumbering
for n, p in enumerate(PERMS):
    for c in range(64):
        PT[n, c] = sum(1 << p[i] for i in range(6) if c >> i & 1)
MASKS = np.arange(64, dtype=np.int64)

def same_up_to_symmetry(mine, theirs):
    if len(mine) != len(theirs):
        return False
    target = np.uint64(sum(1 << c for c in theirs))
    x = PT[:, np.array(mine)]                             # 720 x N
    y = x[:, None, :] ^ MASKS[None, :, None]              # 720 x 64 x N
    bs = np.bitwise_or.reduce(np.left_shift(np.uint64(1), y.astype(np.uint64)), axis=2)
    return bool((bs == target).any())

entries = []
for fn in sorted(glob.glob(ROOT + '/six-circle-arrangements/lean/CircleCount/AngleCert/Data/P*.lean')):
    for m in re.finditer(r'⟨(\d+), \[([\d, ]+)\],', open(fn).read()):
        entries.append((int(m.group(1)), [int(v) for v in m.group(2).split(',')]))
print('entries in the Lean data:', len(entries), ' distinct numbers:', len({i for i, _ in entries}))
bad = 0
for n, (idx, codes) in enumerate(entries):
    mine = table_of_code(lines[idx])
    if not same_up_to_symmetry(mine, sorted(set(codes))):
        bad += 1
        if bad <= 5:
            print('DIFFERENT', idx, mine, codes)
print('tables that differ from my own computation:', bad, 'of', len(entries))
und = [int(l.split()[0]) for l in open(ROOT + '/independent-check/results/my_undrawn.txt') if l.strip()]
print('undrawable list:', len(und), ' entries that are in it:', len({i for i, _ in entries} & set(und)))
