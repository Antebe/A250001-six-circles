#!/usr/bin/env python3
# Which of the 8,761 exclusions have a second confirmation, given the lists of the referees (a6-verify/*/confirmed.txt)?
# Everything is recomputed here from: the exact angle certificates (independent-check/results/angle_certificates.json, also proved in Lean),
# the 21 hyp certificates (independent-check), the referees' lists, and the event lists of my own flow2.cpp (sets.txt).
import glob, gzip, json
from collections import Counter, defaultdict
R = '/tmp/six-circles/'
D, V, I = R + 'six-circle-arrangements/data/', R + 'a6-verify/', R + 'independent-check/'
undrawn = {int(l.split()[0]) for l in open(I + 'results/my_undrawn.txt')}
assert len(undrawn) == 8761
angle = {int(k) for k in json.load(open(I + 'results/angle_certificates.json'))}
lean = {int(l.split()[1]) for l in open(R + 'six-circle-arrangements/lean/angle_covered_6.txt') if l[0] == '6'}
assert angle == lean and len(lean) == 7842
def cls6(k):                                                     # class files of the repository: "6 index class"
    return {int(l.split()[1]) for l in open(D + k + '_nonreal_6.txt') if l.startswith('6 ')}
hyp = cls6('hyp')
def lst(f):
    return {int(l.split()[0]) for l in open(V + f) if l.strip() and l[0].isdigit()}
own = {'lorentz': lst('lorentz/confirmed.txt'), 'qlp': lst('frame_qlp/confirmed.txt'), 'prod': lst('prod/confirmed.txt')}
tc = [l.split() for l in open(V + 'tangent_collapse/confirmed.txt') if l.strip() and l[0].isdigit()]
own['tangent'] = {int(a[0]) for a in tc if a[1] == 'tangent'}; own['collapse'] = {int(a[0]) for a in tc if a[1] == 'collapse'}
kf = lst('keyflow/confirmed.txt')
import os
RUN = os.environ.get('SECOND')                                            # the logs of run_second_check.sh: then the lists are the results of that run and not the stored ones
if RUN:
    def ok(f, word): return {int(l.split()[0]) for l in open(f'{RUN}/{f}') if l[:1].isdigit() and word in l.split()[1:2]}
    own = {'lorentz': ok('lorentz.txt', 'CONFIRMED'), 'qlp': ok('qlp.txt', 'CONFIRMED'), 'tangent': ok('tangent.txt', 'CONFIRMED'), 'collapse': ok('collapse.txt', 'CONFIRMED'),
           'prod': {r['id'] for f in glob.glob(RUN + '/prod_*.jsonl') for r in map(json.loads, (l for l in open(f) if l[0] == '{')) if r['ok']}}
    hyp = {int(l.split()[0]) for l in open(RUN + '/hyp.txt') if l[:1].isdigit() and l.rstrip().endswith('-> VERIFIED')}
    parts = (sum(' CONFIRMED' in l for l in open(RUN + '/box.txt')) == 62, sum(l.startswith('lemma') and 'CONFIRMED' in l for l in open(RUN + '/endstates.txt')) == 24,
             sum(l[:1].isdigit() and 'CONFIRMED' in l for l in open(RUN + '/endstates.txt')) == 5, '60 nodes confirmed, 0 not' in open(RUN + '/trees.txt').read())
    kf = ok('keyflow.txt', 'OK') if all(parts) else set()                    # the class keyflow counts only if its box certificates, end positions and trees are confirmed as well
    assert 'correct: 7842 of 7842' in open(RUN + '/angles.txt').read()
    print('results are taken from', RUN, ' parts of keyflow:', parts)
for k, s in list(own.items()) + [('keyflow', kf), ('hyp', hyp)]:
    print(f'{k:9s} {len(s):4d}  all undrawn: {s <= undrawn}  same as the repository class: {s == cls6(k)}')
# event lists: one line per instance of a motion: "idx rule : targets"; -1 = result drawable or unknown parts, -2 = contains an undrawable five-circle part
inst = defaultdict(set)
for l in open('sets.txt'):
    a, b = l.split(':'); i, r = a.split(); inst[int(i)].add((r, tuple(sorted(int(x) for x in b.split()))))
print('arrangements with event lists', len(inst), ' instances', sum(map(len, inst.values())))
def closure(base):
    U, rnd, n = set(base), {}, 0
    while True:                                                  # rounds: a round uses only arrangements of the earlier rounds, so no circular citation
        n += 1; new = {i for i in undrawn - U if any(all(t == -2 or t in U for t in s) for r, s in inst[i])}
        if not new: return U, rnd
        for i in new: rnd[i] = n
        U |= new
seeds = angle | hyp
S0, _ = closure(seeds); print('from angle + hyp:', len(S0))
base = seeds | set().union(*own.values())
S1, rnd = closure(base); print('with the certificates of lorentz, qlp, prod, tangent, collapse:', len(base), '->', len(S1), ' rounds', max(rnd.values()), Counter(rnd.values()))
print('left:', len(undrawn - S1), ' = keyflow class:', undrawn - S1 == kf)
cites = {}
for f in sorted(glob.glob(R + 'six-circle-arrangements/certs/keyflow/*.json.gz')):
    d = json.load(gzip.open(f, 'rt')); cites[d['id']] = {n['map'] for n in d['nodes'] if n['why'] == 'map'}
assert set(cites) == kf
allc = set().union(*map(set, cites.values()))
print('keyflow files', len(cites), ' cited arrangements', len(allc), ' all in the confirmed set:', allc <= S1, ' none is itself keyflow:', not (allc & kf))
final = S1 | {i for i in kf if set(cites[i]) <= S1}
print('confirmed in total:', len(final), 'of', len(undrawn))
with open('confirmed_all.txt', 'w') as g:
    for i in sorted(final):
        w = 'angle(Lean)' if i in angle else 'hyp' if i in hyp else next((k for k, s in own.items() if i in s), None) or ('keyflow' if i in kf else f'motion:round{rnd[i]}')
        g.write(f'{i} {w}\n')
print(Counter(l.split()[1].split(':')[0] for l in open('confirmed_all.txt')))
