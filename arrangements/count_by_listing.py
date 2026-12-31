"""count_by_listing.py: the arrangements of 1 to 6 circles in the plane whose connected pieces have at most five circles, counted by writing every one of them down.  No formula, standard library only.

An arrangement in the plane is a set of pieces beside each other; a piece is a connected arrangement of k circles with a chosen outer face, and each of its other faces contains again an arrangement (or nothing).
It is written as a nested tuple.  Two arrangements that differ by a deformation of the plane get the same tuple: the pieces are sorted, and of all tuples that differ by a symmetry of a piece the smallest is taken.
At the end each arrangement is identified with its mirror image.  The connected arrangements of 2 to 5 circles are those with a line in ../drawings/drawings_<k>.txt.
Expected: 1, 3, 14, 173, 16951 and, for six circles, 313978.        usage: python3 count_by_listing.py [all]        all: with the pseudocircles that cannot be drawn (1, 3, 14, 173, 16977, 314478)"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'drawings'))
from check_drawings import isomorphisms, lines
N = 6


def faces_of(A):
    face = [None] * len(A); n = 0
    for d in range(len(A)):
        if face[d] is None:
            while face[d] is None: face[d] = n; d = (A[d] & ~3) | ((A[d] + 3) & 3)
            n += 1
    return face, n


class Piece:
    """a connected arrangement on the sphere: its number of circles, its faces, and its symmetries as permutations of the faces (keep: those that keep the orientation, flip: one that reverses it, or None)"""
    def __init__(s, k, name, A):
        s.k, s.name = k, name; face, s.n = faces_of(A); s.keep = []; s.flip = None
        for image, turn in isomorphisms(A, A, True):
            p = [None] * s.n
            for d in range(len(A)): p[face[d]] = face[image[d] if turn == 1 else A[image[d]]]
            if turn == 1: s.keep.append(p)
            else: s.flip = p
        s.signs = (1, -1) if s.flip is None else (1,)                                  # without a symmetry that reverses the orientation the mirror image is another oriented piece: sign -1


CIRCLE = 'circle'


def item(P, sign, outer, inside):
    """the tuple for the piece P with the outer face 'outer' and the arrangements inside = {face: arrangement} in other faces"""
    return min((P.k, P.name, sign, p[outer], tuple(sorted((p[f], a) for f, a in inside.items()))) for p in P.keep)


def mirror(arr):
    out = []
    for x in arr:
        if x[0] == 1: out.append((1, CIRCLE, 1, 0, tuple((f, mirror(a)) for f, a in x[4])))
        else:
            P = PIECES[x[0], x[1]]; inside = {f: mirror(a) for f, a in x[4]}
            out.append(item(P, -x[2], x[3], inside) if P.flip is None else item(P, 1, P.flip[x[3]], {P.flip[f]: a for f, a in inside.items()}))
    return tuple(sorted(out))


def fill(faces, m, ARR):
    """all ways to put arrangements with together m circles into the faces: dictionaries {face: arrangement}"""
    if m == 0: yield {}; return
    for i, f in enumerate(faces):                                                       # f = the first face that is not empty
        for k in range(1, m + 1):
            for a in ARR[k]:
                for rest in fill(faces[i + 1:], m - k, ARR): yield {f: a, **rest}


def sets(items, m, least=None):
    """all multisets of items with together m circles, as sorted tuples;  items[k] = sorted list of the items with k circles"""
    if m == 0: yield (); return
    for k in range(1, m + 1):
        for x in items[k]:
            if least is None or (k, x) >= least:
                for rest in sets(items, m - k, (k, x)): yield (x,) + rest


every = 'all' in sys.argv; PIECES = {}
for k in range(2, 6):
    codes = lines(f'../arrangements/arr_{k}.txt'); drawn = range(len(codes)) if every or k == 2 else [int(l.split()[0]) for l in lines(f'drawings_{k}.txt')]
    for i in drawn: c = codes[i]; PIECES[k, i] = Piece(k, i, [4 * (ord(c[j]) - 48) + ord(c[j + 1]) - 48 for j in range(0, len(c), 2)])
ARR = [[()]]; ITEMS = [[]]; total = []                                                  # ARR[m], ITEMS[m]: all arrangements / pieces (with contents) that have m circles, up to deformation, mirror images still different
for m in range(1, N + 1):
    I = {(1, CIRCLE, 1, 0, ((1, a),) if a else ()) for a in ARR[m - 1]}
    for P in PIECES.values():
        if P.k <= m:
            for s in P.signs:
                for outer in range(P.n):
                    for inside in fill([f for f in range(P.n) if f != outer], m - P.k, ARR): I.add(item(P, s, outer, inside))
    ITEMS.append(sorted(I))
    ARR.append(list({tuple(sorted(a)) for a in sets(ITEMS, m)}))
    S = set(ARR[m]); same = sum(mirror(a) == a for a in S); assert all(mirror(a) in S for a in S); n = (len(S) + same) // 2; total.append(n)
    print(f'{m} circles: {len(S)} arrangements up to deformation, {same} of them equal to their mirror image, so {n} if mirror images count once', flush=True)
want = [1, 3, 14, 173, 16977, 314478] if every else [1, 3, 14, 173, 16951, 313978]
print('as expected:', total == want); sys.exit(total != want)
