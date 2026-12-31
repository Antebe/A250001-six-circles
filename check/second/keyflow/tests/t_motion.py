"""t_motion.py -- the motions of Section 14 carried out in real drawings (my own geometry, sim.py), compared with the list of
events and ends of the checker (repository: keyverify.events) and with my own list (kf.events).
usage: t_motion.py IDS_FILE OUT_JSONL [STRIDE OFFSET]"""
import os as _os, sys as _sys; SIX = _os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; _sys.path[:0] = [_os.path.dirname(_os.path.abspath(__file__)), _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), SIX + '/check/second/tools']
OUT = SIX + '/check/work/tests/keyflow'; _os.makedirs(OUT, exist_ok=True)
import sys, os, json, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, kf, sim, simmp
import mpmath as mp
os.chdir(SIX + '/check/work'); sys.path.insert(0, SIX + '/check/first')
import keyverify as V

PENCILS = [(a, b, d) for d in (0, 1) for a in range(6) for b in range(a, 6)] + [(a, b, d) for d in (2, 3) for a in range(6) for b in range(6) if a != b]


def repo_arr(A):
    G = {}
    for c in range(6):
        L = []
        for d, e in A.seq[c]:
            vid = (c, d, e) if c < d else (d, c, 1 - e)
            L.append((vid, d, e))
        G[c] = L
    return V.Arr(G, dict(A.ins))


def tok_repo(B):
    return kf.LA({c: [(o, e) for _, o, e in L] for c, L in B.G.items()}, B.N).tokens()


def load_wit(ids):
    ids = set(ids); W = {}
    for l in open(SIX + '/check/work/data/wit_6.txt'):
        p = l.split(); i = int(p[0])
        if i in ids:
            v = list(map(float, p[1:])); W[i] = [tuple(v[3 * k:3 * k + 3]) for k in range(6)]
    return W


def mp_check(circ, p, A0, k0, L_repo, L_mine, e_repo, e_mine):
    """the same comparison with exact event polynomials and 80 digits"""
    Dr = simmp.Drawing(circ); roots = simmp.all_roots(Dr, p); t0 = A0.tokens(); ea = simmp.future_on_a(Dr, p[0]) if p[2] < 2 else None
    if not roots or roots[0][1] == ('det',):
        return {'kind': 'end-inf' if not roots else 'end-singular', 'ok': bool(e_repo), 'ok_mine': bool(e_mine), 'mp': 1}
    t1, name = roots[0]; t2 = roots[1][0] if len(roots) > 1 else 2 * t1 + 1
    if t2 - t1 < mp.mpf(10) ** (-40) * max(1, t1): return {'kind': 'close-mp', 'names': [str(x) for x in roots[:3]], 'mp': 1}
    if name[0] == 'plane': return {'kind': 'PLANE-FIRST', 'mp': 1}
    d = (t1 if t1 < t2 - t1 else t2 - t1) / 4
    Pb, Pa = simmp.position(Dr, p, t1 - d, ea), simmp.position(Dr, p, t1 + d, ea)
    Ab, sb = Pb.arrangement(); Aa, sa = Pa.arrangement()
    if Ab is None or Aa is None or Ab.tokens() != t0: return {'kind': 'EXTRACT-mp', 'name': str(name), 'mp': 1}
    ka, _ = Pa.key(); ta = Aa.tokens()
    if name[0] == 'minor': ev = 'minor'
    elif name[0] == 'tri': ev = 'flip'
    else: ev = 'collapse' if A0.cross(*name[1]) else 'create'
    if ta == t0 and ka == k0: ev = 'nothing'
    if not Aa.connected():
        hit_repo = [n for n, B, q in L_repo if B is None and n[0] == ev and tuple(n[1]) == tuple(sorted(name[1]))]
        hit_mine = [n for n, B, q in L_mine if B is None and n[0] == ev and tuple(n[1]) == tuple(sorted(name[1]))]
    else:
        hit_repo = [n for n, B, q in L_repo if B is not None and tok_repo(B) == ta and q == ka]
        hit_mine = [n for n, B, q in L_mine if B is not None and B.tokens() == ta and q == ka]
    good = bool(hit_repo) and all(n[0] == ev and tuple(n[1]) == tuple(sorted(name[1])) for n in hit_repo)
    return {'kind': ev, 'circles': list(name[1]), 't': float(t1), 'ok': good, 'ok_mine': bool(hit_mine), 'sep': float(min(sb, sa)), 'mp': 1}


def run_one(i, circ, out):
    P0 = sim.from_drawing(circ); A0, sep0 = P0.arrangement(); k0, mk = P0.key()
    t0 = A0.tokens(); RA = repo_arr(A0); stats = {}
    for p in PENCILS:
        M = sim.Motion(P0, p); roots = M.first()
        e_repo, L_repo = V.events(RA, k0, p, True)
        e_mine, L_mine = kf.events(A0, k0, p)
        rec = {'id': i, 'p': p}
        if not roots or roots[0][1] == ('det',):
            kind = 'end-inf' if not roots else 'end-singular'
            if roots and len(roots) > 1 and roots[1][0] - roots[0][0] < 1e-7 * max(1, roots[0][0]): kind += '-close'
            rec.update(kind=kind, ok=bool(e_repo), ok_mine=bool(e_mine))
            out.write(json.dumps(rec) + '\n'); stats[kind] = stats.get(kind, 0) + 1; continue
        t1, name = roots[0]; t2 = roots[1][0] if len(roots) > 1 else 2 * t1 + 1
        if t2 - t1 < 1e-8 * max(1.0, t1) or name[0] == 'plane':
            rec.update(mp_check(circ, p, A0, k0, L_repo, L_mine, e_repo, e_mine)); out.write(json.dumps(rec) + '\n'); stats[rec['kind']] = stats.get(rec['kind'], 0) + 1
            if not rec.get('ok', True): stats['MISS'] = stats.get('MISS', 0) + 1
            continue
        d = 0.25 * min(t1, t2 - t1)
        Pb, Pa = M.at(t1 - d), M.at(t1 + d)
        Ab, sb = Pb.arrangement(); Aa, sa = Pa.arrangement()
        if Ab is None or Aa is None or Ab.tokens() != t0:
            rec.update(mp_check(circ, p, A0, k0, L_repo, L_mine, e_repo, e_mine)); out.write(json.dumps(rec) + '\n'); stats[rec['kind']] = stats.get(rec['kind'], 0) + 1
            if not rec.get('ok', True): stats['MISS'] = stats.get('MISS', 0) + 1
            continue
        ka, _ = Pa.key(); ta = Aa.tokens()
        if name[0] == 'minor': ev = 'minor'
        elif name[0] == 'tri': ev = 'flip'
        else: ev = 'collapse' if A0.cross(*name[1]) else 'create'
        if ta == t0 and ka == k0: ev = 'nothing'
        if not Aa.connected():          # a disconnected result: listed with None (the checker refuses such pencils)
            hit_repo = [n for n, B, q in L_repo if B is None and n[0] == ev and tuple(n[1]) == tuple(sorted(name[1]))]
            hit_mine = [n for n, B, q in L_mine if B is None and n[0] == ev and tuple(n[1]) == tuple(sorted(name[1]))]
            rec['disconnected'] = True
        else:
            hit_repo = [n for n, B, q in L_repo if B is not None and tok_repo(B) == ta and q == ka]
            hit_mine = [n for n, B, q in L_mine if B is not None and B.tokens() == ta and q == ka]
        good = bool(hit_repo) and all(n[0] == ev and tuple(n[1]) == tuple(sorted(name[1])) for n in hit_repo)
        rec.update(kind=ev, circles=list(name[1]), t=t1, ok=good, ok_mine=bool(hit_mine), sep=min(sb, sa))
        if not good or not hit_mine or min(sb, sa) < 1e-7 or t1 > 1e5:
            rec = {'id': i, 'p': p, 'float': {k: rec[k] for k in ('kind', 'ok', 'sep', 't')}}; rec.update(mp_check(circ, p, A0, k0, L_repo, L_mine, e_repo, e_mine))
            ev = rec['kind']; good = rec.get('ok', False)
        out.write(json.dumps(rec) + '\n'); stats[ev] = stats.get(ev, 0) + 1
        if not good: stats['MISS'] = stats.get('MISS', 0) + 1
    return stats


if __name__ == '__main__':
    ids = [int(x) for x in open(sys.argv[1]).read().split()]
    if len(sys.argv) > 4: st, off = int(sys.argv[3]), int(sys.argv[4]); ids = ids[off::st]
    W = load_wit(ids); out = open(sys.argv[2], 'w'); tot = {}; t = time.time()
    for n, i in enumerate(ids):
        if i not in W: continue
        s = run_one(i, W[i], out); out.flush()
        for k, v in s.items(): tot[k] = tot.get(k, 0) + v
        if n % 20 == 0: print(n, i, tot, f'{time.time() - t:.0f}s', flush=True)
    print('TOTAL', tot, 'events that are not listed:', tot.get('MISS', 0), f'{time.time() - t:.0f}s', flush=True)
