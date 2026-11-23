"""hyp-AUX: the auxiliary-circle rule (aux7m route dump) with the hyperbolic LP (hyp_lp) as viability test.

T circularizable => for every vertex triple not on a common circle one route consists of 8 circularizable
7-arrangements.  A triple all of whose routes contain an LP-infeasible arrangement proves T non-circularizable.
usage: python3.13 hyp_aux.py dump.txt [maxlp]
output: id V ntriples_tried nlp ndead PROVED a b c u.. | NOPROOF   time
"""
import sys, subprocess, time
import hyp_lp


def load(fn):
    trip = []; U = {}
    for ln in open(fn):
        p = ln.split()
        if p[0] == 'T': tid, V = int(p[1]), int(p[2])
        elif p[0] == 'R': cur = (int(p[1]), int(p[2]), int(p[3]), int(p[4]), []); trip.append(cur)
        elif p[0] == 'r': cur[4].append([int(x) for x in p[1:]])
        elif p[0] == 'U': U[int(p[1])] = p[2]
    return tid, V, trip, U


def blocks_codes(U, idxs):
    inp = ''.join(f'{i} {U[i]}\n' for i in idxs)
    out = subprocess.run(['./angdumpc'], input=inp, capture_output=True, text=True).stdout
    res = {}; cur = None
    for ln in out.splitlines():
        p = ln.split()
        if not p: continue
        if p[0] == 'A': cur = {'id': int(p[1]), 'N': int(p[2]), 'V': int(p[3]), 'C': {}, 'X': {}, 'S': {}}
        elif p[0] == 'C': cur['C'][int(p[1])] = [int(x) for x in p[2:]]
        elif p[0] == 'X': cur['X'][int(p[1])] = (int(p[2]), int(p[3]))
        elif p[0] == 'S': cur['S'][(int(p[1]), int(p[2]))] = int(p[3])
        elif p[0] == 'E': res[cur['id']] = cur
    return res


def main():
    fn = sys.argv[1]; maxlp = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    tid, V, trip, U = load(fn); t0 = time.time()
    dead = {}; nlp = 0
    def isdead(u):
        nonlocal nlp
        if u not in dead:
            A = blocks_codes(U, [u])[u]; ok, _ = hyp_lp.test(A, 'all'); dead[u] = not ok; nlp += 1
        return dead[u]
    cand = sorted([t for t in trip if t[4] and len(t[4]) == t[3]], key=lambda t: (len(t[4]), t[:3]))
    tried = 0; best = None
    for (a, b, c, n, routes) in cand:
        if nlp >= maxlp: break
        tried += 1; proof = []; ok = True
        for r in routes:
            kill = next((u for u in r if dead.get(u) is True), None)
            if kill is None:
                for u in r:
                    if u in dead: continue
                    if isdead(u): kill = u; break
            if kill is None: ok = False; break
            proof.append(kill)
        if ok:
            print(tid, V, tried, nlp, sum(dead.values()), 'PROVED', a, b, c, *proof, f'{time.time() - t0:.0f}s', flush=True); return
    print(tid, V, tried, nlp, sum(dead.values()), 'NOPROOF', f'{time.time() - t0:.0f}s', flush=True)


if __name__ == '__main__':
    main()
