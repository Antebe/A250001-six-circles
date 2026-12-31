# The 8,761 arrangements without a drawing

For each connected arrangement of six pseudocircles that has no line in `../drawings/drawings_6.txt.xz` there is a proof here that **no drawing with circles exists**. The lemmas behind the certificates are proved in the
[paper](../paper/six-circles-proof.pdf); the files here contain the finite part of each proof.

**[`index.csv`](index.csv) has one line for each of the 8,761 arrangements:**

| column | meaning |
|---|---|
| `arrangement` | its number: the line in `../arrangements/arr_6.txt`, counted from 0 |
| `class`, `section` | the method (one of the folders below), and the section of the paper that explains it |
| `crossings`, `plane_patterns` | size, and how many arrangements in the plane it would give |
| `angle_proof` | `yes` for the 7,842 arrangements that also have a proof by angles of triples: exact certificate in `angle/`, and proved in Lean |
| `proof` | the file in this folder |
| `excluded_on` | the day on which the working repository first listed it as excluded (`until 2026-11-23`: before the first commit) |
| `file_from` | the day of the certificate file |

## The classes

| folder | number | idea of the proof | what the files contain | paper |
|---|---:|---|---|---|
| `inherit/` | 4,652 | contains one of the four arrangements of five circles that cannot be drawn | which circle to leave out, and what remains | 6.1 |
| `flow/` | 2,084 | move one circle, or all of them, until something changes for the first time: if every possible change leads to an excluded arrangement, there was no drawing to start with | the motion and the possible changes (for the 427 without an angle proof) | 6 |
| `angle/` | 1,531 | the angles at which the circles cross satisfy linear inequalities that contradict each other | multipliers of the inequalities | 7 |
| `lorentz/` | 116 | signs and logarithms of determinants contradict each other | steps that fix signs, multipliers | 8 |
| `hyp/` | 21 | distances of lines in the hyperbolic plane inside one circle contradict each other | multipliers | 9 |
| `qlp/` | 66 | after a projective map five planes are fixed; linear inequalities for the sphere have no solution | a cover of all positions of the sixth plane, multipliers | 10 |
| `prod/` | 173 | the same with products of two (rarely three) inequalities | the same; 6.2 GB | 11 |
| `tangent/` | 65 | the same with lengths of tangents as further unknowns | the same | 12 |
| `collapse/` | 18 | one circle is moved until triangles have shrunk to points; the limit position does not exist | the same, for the limit positions | 13 |
| `keyflow/` | 35 | motions that also follow the signs of the minors, and end in positions that do not exist | the graph of motions; `nodes/`, `touchpt/`, `fivept/`: proofs for its ends | 14 |

"Undrawable" for five circles means the arrangements 331, 356, 487 and 648 of `../arrangements/arr_5.txt` (Felsner and Scheucher proved this first; our own certificates are `lorentz/5_*.json.gz`, and it is also proved in Lean).

### Order

The certificates of `angle`, `lorentz`, `hyp`, `qlp`, `prod`, `tangent` and `collapse` stand alone: each can be checked without the others. `inherit` needs the four arrangements of five circles. `flow` builds on all of these, in 8 rounds: the
column `round` of `flow/flow_6.csv` says when, and a line uses only certificates and earlier rounds. `keyflow` comes last and cites only what was excluded before. So no proof uses its own result.

## How to check one yourself

*Short tables.* `inherit/inherit_6.csv` can be checked by looking: leave out the named circle and compare with the named arrangement of five circles. A line of `flow/flow_6.csv`, for instance

    319490,1,pencil,c=0;towards=3;sector=1,291157

says: turn circle 0 of arrangement 319490 about its crossings with circle 3, towards it. The only change that can happen first gives arrangement 291157, and that one is excluded (class prod). The rules that say which changes are possible are in
section 6 of the paper. Circles are numbered in the order in which the code of the arrangement meets them. An empty last column: nothing can happen at all, which is a contradiction by itself.

*Certificates.* All others say in the end: *these quantities are positive for every drawing, but this combination of them with positive factors is identically 0*. To check one:

1. from the code of the arrangement, find which quantities are positive (paper, the section in the table);
2. check that every quantity used in the file is one of them, and that its factor is positive;
3. expand the sum and see that it is 0, exactly;
4. for `qlp`, `prod`, `tangent`, `collapse`: check that the file treats every possible case and that its pieces cover all positions.

The formats are described at the top of the checkers. There are two, written separately; the second ones were written from the text of the paper without the first ones.

| class | first checker | second checker |
|---|---|---|
| angle | `check/first/check_cert.py` for `angle_6.jsonl.gz` (1,531) | `check/second/angle/verify_angles.py` for `angle_certificates.json` (7,842) |
| lorentz | `check/first/lbfp_check.py` | `check/second/lorentz/check.py` |
| hyp | `check/first/hyp_cert.py` | `check/second/hyp/hyp_check.py` |
| qlp | `check/first/qverify.py` | `check/second/qlp/mycheck.py` |
| prod | `check/first/prodverify.py` | `check/second/prod/mycheck.py`; 166 of 173 also in Lean |
| tangent | `check/first/tanverify.py` | `check/second/tangent_collapse/tanchk.py` |
| collapse | `check/first/colverify.py` | `check/second/tangent_collapse/colchk.py` |
| keyflow | `check/first/keyverify.py` with `limit.py`, `degen.py`, `fivept.py`, `touchpt.py`, `posit.py` | `check/second/keyflow/own_check.py`, and for its parts `box/`, `trees/`, `endstates/` |
| inherit, flow | `check/first/inherit.cpp`, `flow.cpp` | `check/second/inherit/inherit.py`, `tools/flow2.cpp` with `flow/consolidate.py` |

One certificate alone, after `sh check/setup.sh`:

    cd check/work ; echo 65155 | ./python ../first/tanverify.py                                  # first checker:  prints "6 65155 tangent"
    cd check/work ; echo 6 65155 | ./python ../second/tangent_collapse/tanchk.py                 # second checker: prints "65155 CONFIRMED ..."

## Large files

GitHub does not accept files above 100 MB. 15 certificates of the class `prod` are therefore stored in pieces of 90 MB: `100854.json.gz.part00`, `.part01`, ... To join them: `cat 100854.json.gz.part?? > 100854.json.gz`. The checkers do this by themselves.

## Other tables

[`timeline.csv`](timeline.csv): every state of the two bounds, from the first commit to the last arrangement. The story is in [`../TIMELINE.md`](../TIMELINE.md).
