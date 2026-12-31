"""compare.py (called by ../run.sh in the folder of its logs): canon_6.txt = canonical forms of the list, dcanon_6.txt = canonical forms of the drawings"""
import csv, lzma, os
SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]
canon = [l.split() for l in open('canon_6.txt')]; pos = {c[0]: i for i, c in enumerate(canon)}; S = set(); n = 0
for l in open('dcanon_6.txt'):
    i, _, _, h = l.rstrip('\n').split(';'); n += 1
    if pos.get(h) == int(i): S.add(int(i))
print(len(S), 'arrangements have a verified drawing, sum of their orbit numbers', sum(int(canon[i][5]) for i in S))
und = {int(r['arrangement']) for r in csv.DictReader(open(SIX + '/proofs/index.csv'))}
print(f'one line for each: {n == len(S)}; drawn and excluded lists are complementary: {S == set(range(len(canon))) - und and len(und) == len(canon) - len(S)}')
T = [l.rstrip('\n').split(',') for l in lzma.open(SIX + '/arrangements/table_6.csv.xz', 'rt')][1:]
print('table_6.csv agrees:', T == [[str(i), c[3], c[4], c[1], c[5], '1' if i in S else '0'] for i, c in enumerate(canon)])
