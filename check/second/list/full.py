# End-to-end check of the algorithm as stated in the text: children of all parents (my INSERT + BUILD), canonical form = smallest
# word over all flags, compared as a set with the project's list (each project code re-canonicalised with the same function).
import os, sys, time
from multiprocessing import Pool
from ins import *
SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; DATA = SIX + '/check/work/data/'

def canon_fast(e):
    """smallest breadth-first word over all 8V flags, with early exit"""
    V = len(e) // 4
    best = None
    for s in range(4 * V):
        for o in (1, -1):
            label = [-1] * V
            ref = [0] * V
            order = [s >> 2]
            label[s >> 2] = 0
            ref[s >> 2] = s & 3
            word = []
            qi = 0
            less = best is None
            ok = True
            k = 0
            while qi < len(order) and ok:
                v = order[qi]
                qi += 1
                rv = ref[v]
                for j in range(4):
                    t = e[4 * v + ((rv + o * j) & 3)]
                    w = t >> 2
                    lw = label[w]
                    if lw < 0:
                        lw = label[w] = len(order)
                        ref[w] = t & 3
                        order.append(w)
                    jj = (((t & 3) - ref[w]) * o) & 3
                    x = lw * 4 + jj
                    if not less:
                        b = best[k]
                        if x > b:
                            ok = False
                            break
                        if x < b:
                            less = True
                    word.append(x)
                    k += 1
            if ok and less:
                best = word
    return bytes(best)

def work_parent(pc):
    n = work_parent.n
    I = Insert(parse(pc))
    walks = I.run()
    S = set()
    for w in walks:
        child = I.build(w)
        if not check_arrangement(child, n):
            raise RuntimeError('invalid child')
        S.add(canon_fast(child))
    return I.calls, len(walks), S

def work_target(chunk):
    return [canon_fast(parse(c)) for c in chunk]

def init(n):
    work_parent.n = n

if __name__ == '__main__':
    n = int(sys.argv[1]); procs = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    parents = open(DATA + 'arr_%d.txt' % (n - 1)).read().split()
    target = open(DATA + 'arr_%d.txt' % n).read().split()
    t0 = time.time()
    with Pool(procs, initializer=init, initargs=(n,)) as pool:
        calls = walks = 0
        allc = set()
        for i, (c, w, S) in enumerate(pool.imap_unordered(work_parent, parents, chunksize=1)):
            calls += c; walks += w; allc |= S
            if (i + 1) % 50 == 0:
                print('parents done', i + 1, 'walks', walks, 'distinct', len(allc), 'time %.0f' % (time.time() - t0), flush=True)
        chunks = [target[i:i + 2000] for i in range(0, len(target), 2000)]
        tset = set()
        for L in pool.imap_unordered(work_target, chunks):
            tset.update(L)
    print('n', n, 'parents', len(parents), 'calls', calls, 'walks', walks, 'distinct', len(allc),
          'project list', len(target), 'distinct after my canonical form', len(tset), 'SETS EQUAL:', allc == tset, 'time %.0f s' % (time.time() - t0))
