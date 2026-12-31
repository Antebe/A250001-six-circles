# Referee report: the 62 "box" node certificates of the class keyflow

> **Note.** This report was written by an AI agent (Claude) on 29 December 2026 and is kept as it was written; "referee" and "reviewer" mean that agent. It describes the proof as it was on that day: the gaps in the text that it lists are closed
> in the present paper. Names have changed: `a6-verify/...` and `independent-check/` are now `check/second/`, `src/` is `check/first/`, `certs/` is `proofs/`, `data/` is `arrangements/` and `drawings/`. Programs named here that do not exist in this
> repository were used for comparisons and tests on that day and were not kept; the tests that were kept are in `tests/`.

Referee: Claude (the referee of the classes tangent and collapse), 29 December 2026. Folder: `a6-verify/tangent_collapse/box/`.
Subject: `six-circle-arrangements/certs/keyflow/nodes/<map>_<key>.json.gz`, 62 files, used by 75 nodes of the 35 key-flow certificates
(each file is used at least once; 26 different maps, all of them members of the class). Only this folder was written.

**Correction of my earlier report.** W2 of `../REVIEW.md` says that no file uses the row kinds D, Q2, V, N. That is true for `certs/tangent`
and false for these 62 files. They use the kinds P, C, F (all 62), D as a factor of P (61), Q2 (47), V (46) and N (22); s and l only as factors.
No file of either folder uses A2, C2, M or i; T2 occurs only in `certs/tangent`.

## 0. Verdict

**The 62 certificates: complete. The paper: gaps that can be closed; `ROWS.tex` closes them.** No rule is wrong. I found no wrong acceptance and no
counterexample.
* The gaps are in the text, not in the files. The paper treats the box nodes in one line of Section 14 ("certificates as in Sections 10-12"). Those sections contain
  the terms P, C, N, F and the inequality behind V and Q2 (Lemmas 11.1 and 12.1), and a short description of the 14 charts, the boxes and the weights without proofs
  (11.2). **Not in the paper, but needed:** the sign rule on the line of a crossing pair (K2, used in all files); the quotient rows D (61
  files); the division of a row by common powers of the x_e; the mirror case; and proofs that the charts cover and that the ends of the boxes can be avoided.
  **Not said, but a direct consequence of Lemmas 11.1(e) and 12.1(d):** linear factors and rows C that are known only from the order "in front of" (all files), and vectors
  v(x) in Q2 that depend on the point (47 files). Until now these rules and their proofs existed
  only in the head of `tanverify.py`. `ROWS.tex` states and proves them for exactly the conditions under which the rows are accepted. It is meant to be
  inserted after Lemma 12.1.
* My own checker confirms **62 of 62** files (`box_confirmed.txt`), exactly: no floating point, no random test. The 75 box nodes of the 35 key-flow certificates
  name exactly these 62 pairs (map, key).

## 1. Proofs (`ROWS.tex`)

Every rule was proved from Section 10 and Lemma 12.1; none turned out to be wrong. In the order of the text:

| statement | content |
|---|---|
| Lemma 12.2 | two triple points are independent; signature (1,1) of a plane with a vector Q < 0; Q(U,v)^2 - T_U Q(v,v) >= 0 for U inside and **any** v (0 only if v is a multiple of U); signs in the quadrants of two null lines |
| known signs K1-K3 | the three ways in which a case knows the sign of Q(X,Y): a row of the case, the line of a crossing pair, the order "in front of". K2 is not in the paper. All three are used in all 62 files |
| Lemma 12.3 | the rows s, l, P, C, N, F (strict) and V, Q2 (not strict), each with its exact condition |
| Lemma 12.4 | the 14 charts: every g > 0 with four different gaps lies in exactly one of them, with x in the **open** cube; the coordinates are a homeomorphism |
| reduced form, Lemma 12.5, Example 12.6 | division by common powers of the x_e and by a common integer keeps the sign; the quotient rows D; one D row written out (checked with sympy) |
| weights | (u - x)^a (x - l)^b > 0 in the open box; vectors v(x) with Laurent polynomials as coordinates |
| Prop. 12.7 | the 14 trees of boxes refute the case. The ends of the boxes and equal gaps are avoided because the gaps of the drawings of a case contain an open set (move plane 5 alone), and the exceptions are finitely many hyperplanes. Rows that are not strict are allowed if one strict row occurs on every box |
| cuts, Lemma 12.8 | the leaves of a tree of cuts cover the cube up to finitely many planes; the mirror case has the same drawings and the same key |

Remarks. (a) The mirror case needs no certificate at all: it consists of the same drawings with H_5 replaced by -H_5 (Lemma 12.8). The repository's
checker verifies it anyway; so does mine, by comparing the rows. (b) For a node "all cases with the key" are here always exactly two, a case and its
mirror image; with or without the orientation rule (Lemma 10.2) the list is the same, so these files do not depend on that rule. (c) No pair of circles is
separated by all four others in any of these cases, so the "bits" are never used.
(d) The numbers of the lemmas are those of a test compilation: `ROWS.tex` inserted into the paper of 28 December, before Example 12.2, compiles without
undefined references.

## 2. My checker

`boxchk.py` with `boxrows.py` (rows on a chart) and `boxsys.py` (linear system). No repository code is imported. Taken over from my checker of the
class tangent (`../tools/`): the parser of the codes (`arr.py`), the frame (`frame.py`), the case enumeration and the keys (`cases.py`), and the facts of
a case (`tanchk.Case`: sides, future signs, signs on crossing lines, order "in front of"). New and written from `ROWS.tex`: everything on boxes.

For each file it decides:
1. The map and the key in the file name and in the file agree.
2. In the gauge of the file it lists **all** cases of the map with this key, by my enumeration. Result: always two, mirror images of each other. The file
   refutes one; for the other every row, rewritten with -H_5, is accepted in that case and is the same polynomial (464,955 rows compared).
3. The entry has one tree of boxes for each of the 14 search trees. I generate the 14 trees from the 24 orders of four different numbers. The cuts are
   followed with exact fractions.
4. Each row is built again from the case, in the coordinates x of the chart, after its conditions have been tested; then it is reduced.
5. On each leaf there is at least one strict row (the smallest number is 48 columns), and there are integers m > 0 for which the identity holds.
   The m are found by exact linear algebra on a grid of points (the kernel always has dimension 1). Then the identity is **expanded in monomials with integer
   coefficients**; only this expansion counts.

| | |
|---|---|
| files confirmed | **62 of 62** (`box_confirmed.txt`, `out/boxchk_*.txt`, `.jsonl`) |
| cases | 62 refuted by a certificate, 62 as their mirror images |
| leaves, cuts | 892 leaves, 24 cuts |
| rows (counted per leaf) | P 270,391, F 172,272, C 17,326, Q2 8,139, V 4,326, N 2,032 |
| columns | 1,217,668, of them 1,204,206 of strict rows |
| largest multiplier | 1,154 digits |
| time | 36 minutes of one core |

**The same identities once more, from the definitions** (`boxsem.py`, `out/sem_all_*.txt`). An identity (8) must hold for every symmetric matrix Q, not only for spheres.
For each of the 892 leaves I took a random integer matrix Q and a random rational point x of the box, computed the six planes, the 20 triple points (from
h(X_abc) = det[h, H_a, H_b, H_c], with a determinant routine of its own) and every row as a **number** from its formula in `ROWS.tex`, and added everything up with
the weights and multipliers. **The sum is exactly 0 on all 892 leaves** (all 1,217,668 columns). A random point alone would be no proof; the proof is the expansion. But this test does
not use my polynomials (except for the removed factors c x^k), so an error in them would show here.

Which conditions the files really use (`boxstat.py`, `out/stat.txt`, distinct rows per chart): sign of l known as a row of the case 5,880, on the line of a crossing
pair 12,167, from the order 6,283; C with a point inside 731, on a crossing line 13,741, from the order 2,522; F with two inside points 524, one 18,378,
none (both from the order) 150,658; D 1,712 (40 of them nested), and in each of them a power of x is really divided out (degree 1: 1,392, 2: 298, 3: 22); the
common integer is always 1. So the order of Lemma 12.1(d),(e) carries most of these proofs.

**Pieces that others have confirmed.** The referee of Section 10 (`a6-verify/frame_qlp/`) proved: Lemma 10.1 (this gives the sides, the future signs and my K1), that every
drawing lies in an enumerated case, the orientation rule, that the combinatorial data are constant on a chamber (used in K2), and that the key does not
depend on the gauge. I ran his enumeration on the 41 different pairs (map, gauge) of these files: 500 cases, the same order, tau, future points and
key in all (`out/cmp_frame.txt`). The keys of the 26 maps are the same as those of the key-flow referee (`out/cmp_keys.txt`), so the keys in the file names mean
the same in his checker and in mine. The repository's case list with all linear rows is also the same (`out/cmp_repo.txt`).
**Not covered by anybody else:** K2, K3, the rows C, N, F, V, Q2, D, the charts, weights, cuts, and the identities.

## 3. Attempts to break it

### 3.1 Real drawings

**Every accepted kind of row at real drawings** (`boxreal.py`, all in rational arithmetic). A stored drawing is written in the frame of a gauge and in both
signs of plane 5; its case, its search tree and its point x are computed. The planes, Q, tau and the 20 triple points of the chart are compared exactly with
the circles of the drawing. Then all accepted rows s, l, C, N and random accepted rows P, F, V, D (also nested), Q2 are evaluated at (Q, x), with random
arguments and weights on random boxes that contain x. A fifth of the vectors of Q2 are close to a multiple of U, where the row is almost 0. The same functions are used
as in the checker.

| run | drawings | cases |
|---|---|---|
| all drawable arrangements with a stored drawing that are one change (triangle turned over, digon removed or created) away from the 35 members or the other maps in their certificates (`out/real_near.txt`) | 716 | 1,432 |
| two changes away, a random sample (`out/real_near2.txt`) | 400 | 800 |
| random drawings (`out/real_random.txt`) | 400 | 800 |

| accepted rows evaluated | number | |
|---|---|---|
| s, l | 60,640 and 317,058 | all > 0 |
| D | 242,560, of them 123,421 with a power of x divided out | all > 0 |
| P (also with factors D) | 363,840 | all > 0 |
| C, N, F | 422,620, 30,996, 565,762 | all > 0 |
| V | 530,323 | all >= 0 |
| Q2 | 104,016 with random v and 24,378 with v close to a multiple of U | all >= 0 |
| weights on boxes that contain x | 191,090 | all > 0 |
| polynomial against definition | 2,265,758 | all equal |
| candidates also offered to the repository's `tanverify.Box` | 5,735,440 verdicts, 2,635,783 polynomials | all the same |

No accepted row was negative and no strict row was 0. All 14 trees occurred, each at least 154 times. (18 of the 1,516 drawings have an arrangement for which the
repository's case list is not defined; they were not compared with it.)

**The certificates themselves at real drawings** (`boxtrue.py`, `out/true.txt`). For 116 pairs (file, j) a drawable neighbour j of the map has a stored drawing with
exactly the key of the file. This drawing then lies in the chamber of the certificate, in one of its leaves. There the identity of the leaf gives a sum of real numbers.
Result for all 116: the sum is exactly 0, and it has negative terms, as it must. **Each row that my checker accepts for the case of j is positive** (C 2,093, F 11,593, N 98,
P 19,928, V 100, Q2 215 rows), and each negative row (17,657) is one that it refuses for j, or a product with a point that is on the other side for j.
So the conditions of the rows are exactly what separates the undrawable node from its drawable neighbour.

**Sensitivity** (`boxmut.py`, `out/mutations.txt`). Eleven deliberate errors in the rules (V or Q2 with U outside, wrong sign in V and Q2, N on crossing lines, C on other
lines, F without the nappe, D as a difference, every sign "known", reversed signs on lines, extra relations in the order, a wrong triple point, exchanged gaps) were
all reported by this test at 8 drawings.

### 3.2 Damaged and forged certificates (both checkers)

**Damaged** (`boxbreak.py`, `out/break_damaged.txt`): 33 kinds of one change in a true file, 4 files each, 132 copies. They include the sign of a row l, F, V, a point of a row, a
monomial, a column or row removed or added, the degree, a cut moved, on another edge, removed, inserted or at the border, exchanged or missing trees, key and map in the file,
the case or part missing, order, tau, gauge, bits, a leaf with only V and Q2 left, a coefficient of D (also negative), and coefficient, weight and shift of Q2.
Both checkers refused 130. **Both accepted the same 2, and both are still proofs:** a degree raised on a leaf without Q2 multiplies the whole identity by (u - x); and a
vector v with one single coefficient, changed from 1 to 2, multiplies its row by 4.

**Forged** (`out/break_forged.txt`): all 14 trees get a leaf whose identity is trivially true. 132 offers, 11 kinds: a row N and a row C for the same pair, on a line that
does not cross and on a crossing line; `s Q(X,Y)` with both signs, for a known and for an unknown sign; F with both signs; V with U outside; rows V and Q2 that are identically 0,
alone or with a strict row C X X; a row D whose two parts cancel; an empty leaf. **None was accepted by either checker**, each for the reason that it should have.

### 3.3 True certificates for wrong claims (both checkers)

* *Drawable arrangements* (`boxoffer.py near`, `out/offer_near.txt`). The 716 drawable arrangements of the first run have 1,432 pairs (j, file) in which j has
  the key of the file. 200 were offered, among them all 116 in which the key belongs to the stored drawing of j. **None was accepted by either checker.** The reasons are the
  conditions of the rows (155 times a sign that is not known, 36 F, 5 C, 3 N, 1 Q2), the same in both.
* *Wrong keys of the same map* (`boxoffer.py key`, `out/offer_key.txt`). 100 offers (I stopped the run there; it had been started for 400): 51 with only the key changed, 49 with order and tau of a case
  of the new key, so that every row is tested against that case. **None was accepted by either checker.**

### 3.4 Small tests of my checker (`selftest.py`, `out/selftest.txt`)

31,000 random gap vectors: each lies in exactly one leaf of its file. On 156 leaves (two of each file and all that come from cuts): one multiplier changed by 1, or one end
of the box moved, makes the expansion fail each time; and my multipliers solve the linear system that the repository's checker builds for the same leaf.

**Control.** The repository's checker, called by the same script as in 3.2 and 3.3, accepts all 62 original files (`out/repo_originals.txt`), so its refusals are not an effect of the set-up.

## 4. What I took on trust, and what was not done

* Section 10 (cases, orientation rule, keys): from the referee of Section 10; I only compared the lists. Lemma 12.1: from my earlier report, where I checked its proof.
* That a dead node (map, key) is what the key-flow certificate needs, and that the 75 nodes are used correctly: from the key-flow referee.
* Python's integers and fractions, numpy for integer arrays, python-flint for the solution of the linear systems (its result is only a proposal; the expansion
  in Python integers decides).
* `data/arr_6.txt` for the meaning of the map numbers; for the tests also the drawings of `data/wit_6.txt` and `independent-check/geom.py`.
* Not done: the repository's search programs for box certificates were not run. The row kinds A2, C2, M and i, which `tanverify.py` also accepts and no
  file uses, are not treated in `ROWS.tex`. This replaces the advice in W2 of my earlier report: these four can be removed from the checker (or must be proved); D, Q2, V and N are
  needed. The offers for wrong keys were stopped at 100. The proofs in `ROWS.tex` were read by nobody but me.
* My checker and the repository's use the same file format, so both follow the same definition of the reduced rows and the same numbering of trees and edges. A wrong
  reading of the format could only make an identity fail, not make a false one pass, because every row is positive by itself.

## 5. Files

`ROWS.tex` the text for the paper. `box_confirmed.txt` the 62 confirmed nodes ("map key"). `boxchk.py`, `boxrows.py`, `boxsys.py` the checker
(`python boxchk.py ALL`). `exframe.py`, `boxreal.py`, `boxmut.py`, `boxtrue.py` real drawings. `boxbreak.py`, `boxoffer.py` attacks. `boxrepo.py` the repository's
verdict, `boxcmp.py` comparison of the cases and keys, `boxstat.py` statistics, `selftest.py`, `boxsem.py` the identities from the definitions. `queue.sh`, `queue2.sh` the order of the runs. `out/` all outputs.
