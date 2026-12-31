"""check_data.py: the data that the Lean files contain, compared with the lists of this repository.  Lean proves statements about this data; that it is the right data is checked here.
1. CircleCount/Data.lean: for each of the 609,423 arrangements the number of its plane patterns and its status (1 = drawn, 2 = excluded), against arrangements/table_6.csv.xz.
2. CircleCount/AngleCert/Data/P*.lean: 7,842 tables of regions, against the tables computed here from the codes in arrangements/arr_6.txt.xz.
   The decoder is written from the description of the code only.  Tables are compared up to a renumbering of the circles and the exchange of inside and outside; both leave the statement in Lean unchanged.
usage: check_data.py      (needs numpy)"""
import csv, glob, itertools, lzma, os, re, sys
import numpy as np
SIX = os.path.abspath(__file__).rsplit('/lean/', 1)[0]
lines = lzma.open(SIX + '/arrangements/arr_6.txt.xz', 'rt').read().split('\n')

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

T = list(csv.DictReader(lzma.open(SIX + '/arrangements/table_6.csv.xz', 'rt'))); D = open(SIX + '/lean/CircleCount/Data.lean').read(); wrong = 0
for name, want in (('orbStr', [int(t['plane_patterns']) for t in T]), ('statusStr', [1 if t['drawable'] == '1' else 2 for t in T])):
    have = [ord(c) - 48 for c in re.search(name + r' : String := "([^"]*)"', D)[1].replace('\\\\', '\\')]; same = have == want; wrong += not same; print(f'{name}: {len(have)} values,', 'equal to the table' if same else 'DIFFERENT')
entries = []
for fn in sorted(glob.glob(SIX + '/lean/CircleCount/AngleCert/Data/P*.lean')):
    for m in re.finditer(r'⟨(\d+), \[([\d, ]+)\],', open(fn).read()): entries.append((int(m.group(1)), [int(v) for v in m.group(2).split(',')]))
bad = [i for i, codes in entries if not same_up_to_symmetry(table_of_code(lines[i]), sorted(set(codes)))]; wrong += len(bad)
print('angle entries:', len(entries), 'different numbers:', len({i for i, _ in entries}), 'tables that differ from the ones computed here:', len(bad), bad[:5])
I = {int(r['arrangement']) for r in csv.DictReader(open(SIX + '/proofs/index.csv')) if r['angle_proof'] == 'yes'}; same = I == {i for i, _ in entries}; wrong += not same
print('the same arrangements as in proofs/index.csv (angle_proof = yes):', same); sys.exit(wrong > 0)
