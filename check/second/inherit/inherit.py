"""inherit.py: which arrangements of six pseudocircles contain one of the four undrawable arrangements of five?  All 609,423 are examined, and the result is compared with proofs/inherit/inherit_6.csv.
usage: inherit.py CANON_5 SUB_6      CANON_5: output of 'tool codes arr_5.txt 5',  SUB_6: output of 'tool sub arr_6.txt 6' (for each removed circle the canonical code of the rest)
The circles are numbered in the order in which a scan of the code of the arrangement meets them.  That the four arrangements of five circles have no drawing is checked in the step "five"."""
import csv, os, sys
SIX = os.path.abspath(__file__).rsplit('/check/second/', 1)[0]
code = [l.split()[0] for l in open(sys.argv[1])]; bad = {code[i]: i for i in (331, 356, 487, 648)}; here = set()
for i, l in enumerate(open(sys.argv[2])):
    for k, x in enumerate(l.split()):
        if x in bad: here.add((i, k, bad[x]))
stored = {(int(r['arrangement']), int(r['circle_removed']), int(r['five_circle_arrangement'])) for r in csv.DictReader(open(SIX + '/proofs/inherit/inherit_6.csv'))}
index = {int(r['arrangement']) for r in csv.DictReader(open(SIX + '/proofs/index.csv')) if r['class'] == 'inherit'}
print(len({i for i, _, _ in here}), 'of', i + 1, 'arrangements contain an undrawable arrangement of five circles; same as the stored table:', here == stored, '; same as the class in the index:', {i for i, _, _ in here} == index)
