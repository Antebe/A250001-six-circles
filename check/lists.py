"""lists.py (called by setup.sh): the lists of arrangement numbers that the programs read, from proofs/index.csv and the table of drawings, into check/work/data.
<class>_nonreal_6.txt: lines "6 number class" for one class of proofs;  undrawn.txt: all excluded arrangements;  verified_6.txt: all arrangements with a line in the table of drawings;
undecided_6.txt: what is left before the class keyflow (its certificates may cite only what is excluded without them)."""
import csv, lzma, os
SIX = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); D = SIX + '/check/work/data/'; C = {}
for r in csv.DictReader(open(SIX + '/proofs/index.csv')): C.setdefault(r['class'], []).append(int(r['arrangement']))
for c, I in C.items(): open(D + ('inherit_6.txt' if c == 'inherit' else c + '_nonreal_6.txt'), 'w').writelines(f'6 {i} {c}\n' for i in sorted(I))
open(D + 'undecided_6.txt', 'w').writelines(f'{i}\n' for i in sorted(C['keyflow']))
und = sorted(i for I in C.values() for i in I); open(D + 'undrawn.txt', 'w').writelines(f'{i}\n' for i in und)
drawn = [int(l.split(None, 1)[0]) for l in lzma.open(SIX + '/drawings/drawings_6.txt.xz', 'rt')]; open(D + 'verified_6.txt', 'w').writelines(f'{i}\n' for i in drawn)
assert len(und) == len(set(und)) and len(drawn) == len(set(drawn)) and not set(und) & set(drawn) and set(und) | set(drawn) == set(range(609423)), 'index.csv and the table of drawings do not fit together'
print('lists:', len(drawn), 'arrangements with a drawing,', len(und), 'excluded:', ', '.join(f'{c} {len(I)}' for c, I in C.items()))
