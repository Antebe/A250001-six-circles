"""consolidate.py: do the confirmed certificates and the motion rules together exclude all 8,761 arrangements?
usage: consolidate.py RUN SETS [OUT.csv]      RUN: folder with the logs of run.sh (only what was confirmed there counts);  SETS: output of 'flow2 sets' (the possible first events of every motion)
1. base: the arrangements whose certificate was confirmed in the steps angle, hyp, lorentz, qlp, prod, tangent, collapse;
2. rounds: an arrangement is excluded if for one motion all possible first events lead to arrangements excluded in an earlier round (or to a disconnected one with an undrawable part, -2);
3. keyflow: counts only if its own steps (keyflow, box, endstates, trees) are confirmed and it cites only arrangements excluded in 1 and 2.
OUT.csv: the derivation of the arrangements of 2., in the form of proofs/flow/flow_6.csv."""
import csv, glob, gzip, json, os, sys
from collections import Counter, defaultdict
SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]; RUN, SETS = sys.argv[1:3]
undrawn = {int(l) for l in open(SIX + '/check/work/data/undrawn.txt')}; index = {}
for r in csv.DictReader(open(SIX + '/proofs/index.csv')): index.setdefault(r['class'], set()).add(int(r['arrangement']))
def ok(f, word): return {int(l.split()[0]) for l in open(f'{RUN}/{f}') if l[:1].isdigit() and word in l.split()[1:2]}
assert 'correct: 7842 of 7842' in open(RUN + '/angle.txt').read(), 'the step angle was not confirmed'
angle = {int(k) for k in json.load(open(SIX + '/proofs/angle/angle_certificates.json'))}
own = {'hyp': {int(l.split()[0]) for l in open(RUN + '/hyp.txt') if l[:1].isdigit() and l.rstrip().endswith('-> VERIFIED')},
       'prod': {r['id'] for f in glob.glob(RUN + '/prod_*.jsonl') for r in map(json.loads, (l for l in open(f) if l[0] == '{')) if r['ok']}, **{c: ok(c + '.txt', 'CONFIRMED') for c in ('lorentz', 'qlp', 'tangent', 'collapse')}}
parts = {'box': sum(' CONFIRMED' in l for l in open(RUN + '/box.txt')) == 62, 'end positions': sum(l.startswith('lemma') and 'CONFIRMED' in l for l in open(RUN + '/endstates.txt')) == 24 and sum(l[:1].isdigit() and 'CONFIRMED' in l for l in open(RUN + '/endstates.txt')) == 5,
         'trees': '60 nodes confirmed, 0 not' in open(RUN + '/trees.txt').read()}
kf = ok('keyflow.txt', 'OK') if all(parts.values()) else set(); print('parts of keyflow confirmed:', parts)
for k, s in list(own.items()) + [('keyflow', kf)]: print(f'{k:9s} {len(s):4d} confirmed, all of them excluded in the index: {s <= undrawn}, the whole class: {s == index[k]}')
inst = defaultdict(list)
for l in open(SETS): a, b = l.split(':'); i, r, w = a.split(); inst[int(i)].append((r, w, tuple(sorted(map(int, b.split())))))
print('motions with their possible first events:', sum(map(len, inst.values())), 'for', len(inst), 'arrangements')
U = base = angle.union(*own.values()); how = {}; n = 0
while True:
    n += 1; new = {}
    for i in undrawn - U:
        L = [x for x in inst[i] if all(t == -2 or t in U for t in x[2])]
        if L: new[i] = min(L, key=lambda x: (len(x[2]), 'SOIPVLE'.index(x[0]), x[1]))
    if not new: break
    how.update((i, (n,) + x) for i, x in new.items()); U = U | set(new)
print(len(base), 'by certificates,', len(how), 'more by motions in rounds', dict(sorted(Counter(h[0] for h in how.values()).items())), '; left:', len(undrawn - U), '; these are the class keyflow:', undrawn - U == index['keyflow'])
cites = {}
for f in glob.glob(SIX + '/proofs/keyflow/*.json.gz'): d = json.load(gzip.open(f, 'rt')); cites[d['id']] = {x['map'] for x in d['nodes'] if x['why'] == 'map'}
print('keyflow cites', len(set().union(*cites.values())), 'arrangements, all excluded before:', set().union(*cites.values()) <= U)
final = U | {i for i in kf if cites[i] <= U}
NAME = {'S': 'shrink', 'I': 'inward', 'O': 'outward', 'P': 'pencil', 'V': 'pivot', 'L': 'parallel', 'E': 'edge pivot'}
T = [[str(i), str(how[i][0]), NAME[how[i][1]], '' if how[i][2] == '-' else how[i][2], ' '.join('undrawable-five-circle-part' if x == -2 else str(x) for x in how[i][3])] for i in sorted(how, key=lambda i: (how[i][0], i))]
print('same derivation as proofs/flow/flow_6.csv:', T == list(csv.reader(open(SIX + '/proofs/flow/flow_6.csv')))[1:])
if len(sys.argv) > 3: w = csv.writer(open(sys.argv[3], 'w', newline=''), lineterminator='\n'); w.writerow(['arrangement', 'round', 'motion', 'where', 'possible_first_events_lead_to']); w.writerows(T)
print('confirmed in total:', len(final), 'of', len(undrawn))
