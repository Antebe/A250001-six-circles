# Referee report: the class "prod" (Section 11 of the paper), 173 arrangements

> **Note.** This report was written by an AI agent (Claude) on 29 December 2026 and is kept as it was written; "referee" and "reviewer" mean that agent. It describes the proof as it was on that day: the gaps in the text that it lists are closed
> in the present paper. Names have changed: `a6-verify/...` and `independent-check/` are now `check/second/`, `src/` is `check/first/`, `certs/` is `proofs/`, `data/` is `arrangements/` and `drawings/`. Programs named here that do not exist in this
> repository were used for comparisons and tests on that day and were not kept; the tests that were kept are in `tests/`.

Referee: Claude (Anthropic model), adversarial review, 29 December 2026, working alone in `ROOT/a6-verify/prod/`
(ROOT = `/tmp/six-circles`). Nothing outside this folder was written: the repository's Python was run
with `python -B` (no bytecode), Lean was run on the repository's data modules without `-o` (no output files); afterwards no file of the
repository was newer than my first file. Four temporary lists in the session scratchpad were deleted.

## Verdict

**Gaps that can be closed; I closed them for this class.** I found no fatal gap and no wrong certificate. All 173 certificates are
confirmed by my own complete checker, which uses no code of the repository (only the definitions of the certificate format); 166 of them in addition by Lean on data that I showed
to be identical to the certificates, plus my independent checks (a) and (b).

The gaps, all closed here (details in the table of findings):

1. **The text of Section 11 does not describe three things that the checker accepts and the certificates use** (fixable): slack
   certificates with positive semidefinite Bernstein forms in frames (6 files: 100854, 112372, 324806, 442903, 442904, 442909), split nodes
   (21 files), and the division of every term by a monomial (all chart files). The repairs are short lemmas (Part A); my own checker
   implements exactly the repaired statements and accepts every file.
2. **The Lean evidence had holes** (closed): the build log covers 182 of the 362 data modules, and for three modules (B107588, B289440,
   B324806) the stored build output is older than the current source. I re-ran Lean myself (Part E); and independently of Lean every file
   is confirmed by my own checker.
3. **Everything outside Lean that the class rests on** (the case lists, the keys across gauges, the validity of every term, the reduction
   to "no drawing", the cover) I re-derived and re-implemented independently and tested on true drawings: no discrepancy.

## What was checked, in numbers

| point of the brief | files | how | result |
|---|---|---|---|
| (b) cases, gauges, keys | 173 | my own exact enumeration (own arrangement data, own orientation rules, own keys) against the repository's, all 274 gauges | identical: 1,720 cases, none only in one list; all 870 certified cases are mine; my key logic accepts all 173 (435 first-gauge keys) |
| (a) validity of every term | 173 | my own rules (Lemmas 10.1, 11.1), sorted triples required | 3,707,606 term occurrences (L 3,293,357, S 156,190, A 126,966, D 73,434, N 32,497, cubic 25,162), all valid |
| (a), (b) on true drawings | - | 2,626 drawable arrangements near the class (1,744 sharing 2 to 6 of their six five-circle parts with a class member, 916 index neighbours), 8,321 arrangement-gauge pairs, both signs of H5: 16,642 exact placements in the frame | the drawing's case always in my list and in the repository's, key = key from the drawing's own Lorentz forms, all 514,674 rows, 1,369,108 D, 137,604 N, 415,172 nappe and 82,863 signature terms with the assumed sign (the repository's rows and nappe terms likewise) |
| (c) the lemmas of Section 11 | - | read and proved (Part A); orientation Lemma 1 tested exactly (360,000 configurations, control pattern shows both signs) | correct; gaps of the text listed and repaired |
| (d) the 7 files Lean does not check completely | 7 of 7 | my own complete checker (Part D) | all 7 verified: 112372 (54 s), 324806 (83 s), 442903 (157 s), 442904 (154 s), 442909 (98 s), 426822 (117 s), 100854 (723 s, 21.5 million entries, cubic terms) |
| other 166 files, own checker | 166 of 166 | same | all verified. Over the 173: 870 cases, 435 keys, 8,816 boxes, 300 cones, 101 slack certificates, 270 tree nodes, 179,497,414 entries; at most 630 MB, 4,912 s in all |
| Lean link | 172 of 173 | Lean data modules against the JSON (digests of every entry list), modules re-run by me | 166 files completely in Lean and 6 partially (as CERTS.md says), every entry list equal to the JSON; 100854 not in Lean; re-run by me: 362 of 362 data modules, 362 accepted (3429 s, at most 2695 MB) |
| breaking | - | 535 + 81 altered files (both checkers); 54 altered large files (my checker; frame variants also by the repository's box check); 28 frame variants (both); 321 certificates offered for close drawable arrangements (both) | no altered or offered file accepted by either checker, except frame variants that are themselves valid certificates (both checkers agree on all 28) |

`confirmed.txt` lists the 173 indices with the method: `own` (my complete checker) for all 173, and `lean+ab` in addition for 166 (every Lean data module re-run by me).


## The list of findings, classified

No finding is fatal. "Closed" means: repaired here, and checked by my own programs for every file of the class that uses it.

| # | finding | where | class | status |
|---|---|---|---|---|
| 1 | Slack certificates (sum = minus a polynomial with positive semidefinite Bernstein coefficient forms, optionally in a frame Q = (DB)^T Q' (DB)) are accepted by the checker and used in 6 files (100854, 112372, 324806, 442903, 442904, 442909), but not described in the paper, whose eq. (11.1) requires an identity = 0 | Sec. 11.1-11.3; `prodverify.psd_slack`, `frame_tot` | fixable | closed: lemma in Part A; my own implementation of the slack test and of the frame substitution accepts all 101 slack boxes; it agrees with the repository's on 28 altered frames |
| 2 | Split nodes (blow-up x_a = v_a v_b of a square corner) used in 21 files are not among the "three further steps" of Sec. 11.2 | Sec. 11.2; `tree_refute` | fixable | closed: lemma in Part A; implemented in my checker |
| 3 | Each term is divided by the largest monomial of the box coordinates dividing it (in polynomial charts: of the content axes); part of the meaning of every box certificate, not stated | Sec. 11.1-11.2 | wording | closed (one sentence, Part A) |
| 4 | Charts: the code accepts any family of rooted trees that covers the 24 orders of the gaps, the text speaks of the 14 search trees | Sec. 11.2 | wording | - |
| 5 | Lemma 11.1 (d), second half ("in the same way ... mu P + R"): needs that 1/mu_0 is in the timelike interval (harmonic mean of the roots) | Sec. 11.1 | wording | closed (Part A) |
| 6 | "the files have 8.6 GB": 6.25 GB, the rest are the split copies `*.part*` | Sec. 11.3 | wording | - |
| 7 | The case derivation reads `pcert`'s environment variables (`VERT`, `NCW`, `NCS`, `RCS`, ...) at import time; under `VERT=1` valid nappe terms would be refused (never a false acceptance) | `pcert.py`, `prodverify.py` | robustness | - |
| 8 | `frame_agrees` compares two cofactor implementations at one point only (weak as a test; the two agree) | `prodverify.py` | robustness | my implementation agrees with both |
| 9 | Trusted items 3 and 4 of Sec. 16 (the case list made by the same function in search and check; the chamber data read at one floating-point point) | Sec. 16 | - | closed for this class: my exact, independent enumeration gives the same 1,720 cases in all 274 gauges; constancy on the chamber proved (Part A) |
| 10 | The validity of the terms (signs of the rows) is outside Lean and was checked only by `prodverify` | CERTS.md "Still trusted" | - | closed: all 3.7 million term occurrences valid by my own derivation; rows tested on 16,642 true placements |
| 11 | The exporter JSON -> Lean data is trusted in CERTS.md | `export_cert_lean.py` | - | closed for the 166 + 6 partial files: every entry list of every case in Lean has the same digest as in the JSON |
| 12 | Lean build evidence: the build log lists 182 of 362 data modules; three modules (B107588, B289440, B324806) have an `.olean` older than their current source (regenerated on 22 December after the build) | `lean/.lake`, `Data/build.log` | evidence gap | closed: re-run by me: 362 of 362 data modules, 362 accepted (3429 s, at most 2695 MB); the three stale modules first, all accepted |
| 13 | `chi.coherent` cannot orient some arrangements (returns None); the repository then stops with an assertion | `chi.py` | robustness | never for the 173; my implementation does not need it |
| 14 | Section 16's control "185 certificates offered for another, drawable arrangement: all refused" | Sec. 16.2 | - | repeated independently: 321 offers to the closest drawable arrangements, all refused by both checkers (24 of them only by the validity of the terms) |

## Part A: the text of Sections 10 and 11, lemma by lemma

Read: `paper/s2.tex`, `paper/s6.tex` (Sections 10, 11), `paper/s7.tex` from line 97 (Section 16), `src/work_qlp/ORIENTATION_RULES.md`,
`lean/CERTS.md`, and the code the argument rests on: `src/work_qlp/prodverify.py` (all 1,169 lines), `qlp.py` (`tdata`, `geom`), `pcert.py`
(`Frame`, `describe`, `cases`), `chi.py`, `subdiv.py` (`split`), `src/hyp_lp.py` (`blocks`), `src/angdump.cpp`, `src/arrlib.h` (map conventions),
`src/export_cert_lean.py` (grammar, coefficient and triple handling), and in Lean `CircleCount/ProdCert/Sound.lean` (semantics `planeG`, `cofR`,
`XG`, `QR`, `termG`, `TermPos`, `CaseRefuted`), `SoundBox.lean` (`BoxRefuted`, `BCaseRefuted`), `SoundSplit.lean` (`SBoxRefuted`, `SCaseRefuted`).

Classification: **fatal** = the argument as used is wrong; **fixable** = a step is missing or wrongly stated, the repair is given;
**wording** = the text is imprecise or incomplete but the intended statement is right and is what the programs check.

## Section 10 as used by Section 11

**Frame (10.1).** Correct. By openness any four planes are independent; with H0..H3 coordinate forms and H4 = (1,1,1,1) (possible because
H4 = sum a_k H_k with all a_k != 0, rescale the coordinates by a_k) the sixth form is (a,b,c,d) up to a non-zero factor; the sign of the factor
is absorbed by reversing the chamber and changing tau_5, so both representations are enumerated. All 15 minors are +-1 or +-sums of
consecutive gaps, hence of constant sign in a chamber.

**"The combinatorial data of a chamber are constant in it" (trusted item 4 of Section 16).** I proved it: on the line L_ij the rays are
+-X_ijk, and H_l(X_ijk) = +-det(H_i,H_j,H_k,H_l); in the coordinates (H_a, H_b) of the 2-plane, det(X_ijk, X_ijl) = D(ijkl) D(ijab) by the
2x2 Plucker relation, so the cyclic order of the eight rays, the sign vectors of the sectors and the identification ray = +-X are functions of the
signs of the 4x4 minors only. (The repository reads them at one floating-point sample point; my own derivation reads them exactly, see Part C.)

**Lemma 10.1 (rows).** (a)-(d) correct as stated. Details I checked: the eight sign vectors on a line are pairwise different (so the sector of a
vertex is determined by its target sign vector); for |K| < 4 exactly one of the two paths between the vertex sectors has |K| rays, and its
rays are exactly the labels K, each once (path of length l <= 4 flips l distinct labels, of length l > 4 flips 8 - l); the short path is the
future timelike angle (< pi), so the signs of its rays are the future signs; for k not in K the line H_k = 0 misses both timelike angles.
(c): both roots of Q(P + lambda R) are positive (product Q(P,P)/Q(R,R) > 0, sum -2Q(P,R)/Q(R,R) > 0).

**Orientation (Lemma 10.2, ORIENTATION_RULES.md).** I read the proof (one disc; all discs; the coherent orientation) and found no error.
Remark (wording): `chi.coherent` may fail to orient all circles (it returns None; in my drawing test this happened in 32 of 16,642
placements, for drawable arrangements); the repository then stops with an assertion instead of dropping cases, so this is safe. For the 173 class members it never fails.
My own implementation orients the circles from the map directly (disc on the left), no inference needed. I tested Lemma 1 (one disc) in exact
arithmetic (`orient_test.py`): 20,000 random rational six-point configurations, all rotations, 360,000 determinants: always +1 for x x y y z z and
x x y z y z, while the unused pattern x y y x z z shows both signs (the test can fail).

**Keys (Lemma 10.3).** Correct: flipping all tau changes no minor of four oriented forms, a change of coordinates multiplies all minors by one
sign, positive rescaling changes nothing; so the key is a property of the drawing. A drawing lies in some case of every gauge (complete
enumeration), so its key occurs in the first gauge.

## Section 11

**Lemma 11.1 (terms).** (a)-(e) correct. In (d) the sentence "in the same way the vectors mu P + R with the midpoint mu_0" needs one more line
(**wording**): mu_0 P + R = mu_0 (P + R/mu_0), and 1/mu_0 = 2/(1/lambda_1 + 1/lambda_2) is the harmonic mean of the two roots, so it lies in the
timelike interval; hence mu_0 P + R is future timelike and Q(mu_0 P + R, X) < 0. (e) uses the signature (3,1) of Q; no certificate of the class uses
R terms anyway (census below). The code's sign conventions for A (A_1 with factor c_X c_P, A_2 with c_X c_R) are right: every product in A_1 contains
X', P' once and R' twice (in A_2: X', R' once, P' twice), so with P' = c_P P, R' = c_R R, X' = c_X X, A_1 = c_X c_P times the unsigned
expression and A_2 = c_X c_R times it.

**Certificates (eq. 11.1)** correct. Census of what the 173 files actually use (from my parse of all files): terms L (173 files), D (173),
N (150), A (96), S (36), C (cubic, only 100854, inner L, D, N, A); no R and no H terms; tree nodes split (21 files), cut (2: 100854, 426822),
flip (7), polynomial charts (1: 426822); slack certificates psd/frame (6: 100854, 112372, 324806, 442903, 442904, 442909); no hsplit, no lift,
no sector or corner splits at the chart level; every case by cones has the single cone M = I4.

**Regions (11.2).**
- *Charts.* Correct. The code accepts any rooted trees whose union covers the 24 strict orders of the gaps (not only the 14 search trees of the
  text); the argument is the same (**wording**). The map g -> x (g_root = 1) is a diffeomorphism of the open chart region onto (0,1)^3.
- *Division by monomials* (**wording, missing in the text**): every term is divided by the largest monomial of the box coordinates that
  divides it before the identity is formed (and, in a polynomial chart, by the largest monomial in the 'content' axes). This is part of the
  meaning of every box certificate. Repair: one sentence, "each t_m may be divided by a monomial in the coordinates, which is positive on the
  open box".
- *Split nodes* (**fixable, missing in the text**; used by 21 files): on a region with lo_a = lo_b = 0, hi_a = hi_b = h the two maps
  (v_a, v_b) -> (v_a v_b, v_b) on {0 < v_a < 1, 0 < v_b < h} and the mirror image cover the open region up to the diagonal x_a = x_b; each is a
  monomial (unimodular) change of the toric chart, exponent matrix E A S. Repair: add this as a fourth step.
- *Cuts, reflections* correct as stated (the code also requires the region to stay in [0, inf)^3 under reflections, which is what makes the
  positive monomials positive).
- *Polynomial charts* correct as stated. The code checks in addition that the Jacobian of phi is not identically 0; this is in fact implied by
  G(phi(x)) = m(x) g(x), m > 0 (x -> [g(x)] is a local diffeomorphism into projective 3-space and factors through phi), so the text is complete.
  The proof needs "phi(U) is open for U open" (true where the Jacobian does not vanish, a dense open subset) and "an open subset of a closed box
  lies in the open box"; both are one line.
- *Slack certificates* (**fixable, missing in the text**; used by 6 files, 9 cases): the box identity may be replaced by
  sum c y^beta (1-y)^(k-beta) t(q, x(y)) = - sum_g y^g (1-y)^(n-g) Phi_g(q) with every Phi_g a positive semidefinite quadratic form in q, optionally after
  the substitution Q = (D B)^T Q' (D B), B an invertible integer matrix, D = diag of monomials in the box coordinates. Repair (the lemma):
  on the open box every y^g (1-y)^(n-g) > 0, so the right side is <= 0 for every q, while at a realization the left side is > 0. In a frame, for each
  y of the open box q' -> q = S(y) q' is a bijection (det(D B) != 0 because the monomials are positive), so the left side is <= 0 for every q as
  well. (The lift variant of the code is not used by any file.)
- *Cubic terms* correct (a row times a valid term is positive; at least one inner term strictly positive).

**What is checked (11.3)** matches `prodverify.py` except for the omissions above. Wording: "the files have 8.6 GB" counts the 2.94 GB of split
copies (`*.part*`) twice; the 173 files have 6.25 GB (Table 2 of Section 16 says 6.2 GB, which is right).

**Reduction "no open set of sixth planes" -> "no drawing" (point (b) of the brief).** Correct. Fix the quadric q of a drawing in a case; the set
of gap vectors g > 0 for which (q, g) realizes the case (same arrangement, same tau, same bits, same chamber) is open (all conditions strict,
future nappe continuous) and closed under g -> s g; all valid terms are positive on it. Lean's `CaseRefuted` / `BCaseRefuted` /
`SCaseRefuted` say that such a set is empty, for every q; the statements quantify over all real q and use the undivided terms at the gap
vector (`termR order I4 g q t = termG order (gN g) q t`), so the only hypothesis left outside Lean is the validity of the descriptors.
Boundaries between charts, boxes and cones are measure-zero sets; an open set minus them is non-empty.

## Part B: `prodverify.py` read line by line for points (a)-(c)

Verdict on the code: it checks everything the argument needs, and the constraints of a case are derived correctly. I found no error that
could let a false certificate through. Notes (none of them a soundness problem):

1. **Rows of a case** (`pcert.describe`, called through `chi.cases` / `pcert.cases`): the sector of each vertex from its target sign vector
   tau_k * side_k; K = the circles separating the two vertices; the rays on the path of length |K| are the future inside points with the sign of
   the ray against the cofactor vector; the other triple points of the line are outside; for K empty the end rays P, R of the common sector give
   the row -Q(P', R') > 0 and the arc vector P' + lambda R'; for |K| = 4 one bit per pair; for non-crossing pairs the four triple points are outside;
   all pairs of future inside vectors give -Q(x, y) > 0. This is Lemma 10.1. My exact re-derivation gives the same row sets for all 1,720 cases of
   all 274 gauges of the 173 files (Part C).
2. **Which rows a term may use** (`valid_rows`, `arc_rows`, `Terms.get`): only single-vector rows without a lens parameter; arcs only from rows
   -Q(X', P' + lambda R') with the row -Q(y, y) of the same arc vector present; D needs a common crossing pair or two inside points; N a common
   non-crossing pair; A an arc, X inside, P and R outside; R an inside point; C a valid row times a valid term; H only below its own divisor split.
   Correct.
3. **Environment dependence** (robustness): `pcert` reads `VERT`, `OWN`, `RCS`, `FOREIGN`, `FDL`, `NCW`, `NCS` at import time and `prodverify`
   does not reset them. Under `VERT=1` the arc rows disappear (A terms would be refused); `NCW`, `NCS`, `RCS` only add rows of two or more
   vectors, which `valid_rows` ignores. So an environment can make the checker refuse a correct file, never accept a wrong one.
4. `frame_agrees` compares the two cofactor implementations at one integer point only; as a check of a polynomial identity this is weak, but the
   two functions compute the same formula, and my own implementation agrees with both.
5. `split_checked`: the inner loop's parallelism test is vacuous when the first coordinates vanish, but the final assertion tests full
   parallelism and equal zero patterns, so a wrong split cannot pass. Every stored cone case has the single cone I4 anyway.
6. `chi.coherent` can fail (returns None) for some arrangements; `chi.cases` then stops with an assertion, the file is refused. Never the case
   for the 173.
7. The file chooses `chi` (0, 1, 2) and `vsplit`. All 173 files use `chi = 2` (both orientation rules), so all of them rest on Lemma 10.2.
   `vsplit` only changes which edge is bisected; every split is checked to be a subdivision.
8. Slack certificates (`psd_slack`, `frame_tot`, `lift`): the Bernstein conversion s_g = sum_{e <= g} C(n - e, g - e) a_e (unnormalized basis
   y^g (1-y)^(n-g)), the exact PSD test by symmetric elimination, the frame substitution q_m = sum_n S[m][n] Z^(W_I + W_J) q'_n with
   S[m][n] = B[I][a] B[J][b] + [I != J] B[J][a] B[I][b], the degree growth 4 max W, and the lift identity
   y^base (1-y)^(n-base) v^T G v = (the forms at base, base + e_a, base + 2 e_a, base + e_a + e_b) are all correct. Not described in the paper.
9. Polynomial charts (`pchart_refute`): conditions (1)-(5) of the comment block are checked exactly and suffice (Part A).
10. Reflections (`flip_refute`): every region stays in [0, inf)^3, the substitutions map open regions into open regions, so the monomials divided
    out are positive. Correct.
11. Memory: `verify` loads a whole file; 100854 needs about 20 GB. A full repetition of the audit needs such a machine (my own checker streams
    one box at a time and needs well under 1 GB).

## Part C: my own derivation of the cases, and the validity of every term (points (a) and (b))

Programs: `myarr.py` (arrangement data from the code), `myframe.py` (frame, chambers, cases, rows, orientation rules, keys), `myvalid.py`
(validity rules), `cmp_cases.py`, `check_terms.py`. Results: `cmp_cases.jsonl`, `check_terms.jsonl`.

- **Arrangement data.** From the code alone: curves (numbered by first dart), faces (left of d traced by cw(tw[d])), sides with the disc of a curve
  = its side not containing the face of dart 0, vertex sides, cyclic orders with the disc on the left. Identical to the output of the
  repository's `angdump` (X, S, C) for all 173 arrangements.
- **Cases, exactly.** For each of the 120 chambers: the planes at the integer point g = (1, 2, 3, 5); on every line the eight rays +-X_ijk sorted
  exactly in the coordinates (H_a, H_b) of the line; sector sign vectors from the sum of consecutive rays; for every tau with tau_0 = 1 the vertex
  sectors from tau_k * side_k, the set K, the short path, the future signs, the |K| = 4 alternatives, the consistency of future signs, the four
  outside points of every non-crossing line; the two orientation rules read along the map's orientation (no inference of orientations); the key
  from the 15 minors of the oriented forms. The combinatorial data are functions of the signs of the minors (proof in Part A), so one exact point
  per chamber suffices.
- **Result (b).** For all 173 files and all their 274 gauges my case list equals the repository's (as sets of (chamber, tau, linear rows, arcs)):
  1,720 cases, none only in mine, none only in the repository's. Every one of the 870 certified cases is one of mine. My own key logic
  (Lemma 10.3 with my keys) accepts every file (435 keys in the first gauges). All certified cases have empty `bits`: no class member has a pair
  separated by all four other circles, so the |K| = 4 branch is never used in this class.
- **Result (a).** Every term of every certified case is valid by my rules (sorted triples required, because the cofactor sign depends on the order
  and the exporter passes triples to Lean unchanged): 3,707,606 term occurrences (counted once per entry array, 9,116 arrays): L 3,293,357,
  S 156,190, A 126,966, D 73,434, N 32,497, cubic 25,162 (inner L, D, N, A). No invalid term.

## Part C': true drawings in the frame (point 3 of the brief)

Programs: `mydraw.py`, `test_draw.py`, selection `draw_selection.json` (`share5.cpp`, `near_drawable.json`). Results: `draw_test.jsonl`,
`draw_test_extra.jsonl`.

- **Selection.** Drawable arrangements most similar to class members: for each class member the up to 14 drawable arrangements sharing the most
  of their six five-circle sub-arrangements with it (1,744 arrangements: 994 share 3, 682 share 4, 51 share 5, 6 share all six, 11 share 2), plus the
  three nearest drawable indices on each side of every class member (916). 2,626 of them have a stored drawing (`wit_6.txt`, 177 from the other
  `wit_6_*.txt`).
- **Method, exact.** The drawing's circles (dyadic numbers, scaled to integers) -> rigorous crossing sequences (ball arithmetic, independent-check
  `geom.py`) -> its map -> isomorphism to the map of the code (canonical BFS labellings) -> code curve to drawn circle, and for every circle whether
  the code's disc is the inside of the drawn circle. Circles -> linear forms on R^{3,1} (F < 0 inside the drawn disc), Q = diag(1,1,1,-1). For each
  gauge (identity, the gauges of the near class member's certificate, one random gauge) and each sign of H5: the frame coordinates, chamber, gaps,
  tau (with tau_0 = 1, the other nappe called future when needed), the quadric in the frame, all in rational arithmetic.
- **Checks per placement.** (1) The drawing's case (chamber, tau, and the actual inside triple points with their actual future signs) is exactly
  one case of my list (with the orientation rules) and of the repository's (`describe`, `chi.passes_exact`); (2) the key of that case equals the key
  computed from the drawing's own Lorentz forms, gauge-free; (3) every linear row of the case (mine, and the repository's `valid_rows`) is
  positive, every D (crossing lines and pairs of inside points) and N term positive, both nappe terms of every (future inside point, arc) positive
  (mine and the repository's `arc_rows`), signature terms for random integer vectors non-negative.
- **Result.** 2,626 arrangements, 8,321 arrangement-gauge pairs, 16,642 placements: 514,674 rows, 1,369,108 D, 137,604 N, 415,172 nappe,
  82,863 signature terms (and the repository's 514,674 rows and 415,172 nappe terms): **no failure**. In 32 placements the repository's
  `chi.coherent` cannot orient the circles (the rule is not applicable; the repository would stop with an assertion, a refusal); my
  implementation handles them, and the drawing's case passes my filter there too.

## Part D: my own complete checker (point (d), and beyond)

Program `mycheck.py` (with `myterms.py`, `myframe.py`, `myvalid.py`, `myarr.py`, `mycert.py`, `jsplit.cpp`); it imports no repository code. The
certificate is split by my streaming C++ parser into a small skeleton and a seekable entry file (tested equal to Python's JSON on the 60 smallest
files), and checked one box at a time (at most 630 MB of memory, against about 20 GB for the repository's checker on 100854).

What it checks, for a file: (1) my case enumeration in every gauge of the file; a certified case of the file refutes those of my cases with the
same chamber and signs in which *all* its terms are valid by my rules; the key logic over the gauges with my keys; (2) the cover: the charts cover
the 24 orders of the gaps, the boxes of every chart tile the cube (pairwise disjoint interiors, total volume), the regions of every tree node
(split: square corner, children with hi_s = 1 and exponent matrix E A S; cut: strictly inside; reflection: region in [0, inf)^3, hi_b <= 1;
polynomial chart: G(phi(x)) = m(x) g(x) exactly, m > 0 and phi(region) inside the w-box by Bernstein coefficients, Jacobian not identically 0;
boxes tiling the region), cones (any edge bisection of I4 accepted; all stored cones are I4); (3) every identity expanded exactly with FLINT
(`fmpz_mpoly`): the terms built from my frame, written in the box coordinates (monomial chart, division by the largest monomial, box
substitution, the common positive factor prod den_j^D_j), Bernstein multipliers, sum = 0; slack certificates: the Bernstein coefficient forms
of minus the sum (degree D_j + max k_j, plus 4 max W in a frame) positive semidefinite by exact symmetric elimination, the frame substitution
q = S(y) q' done by me; cubic terms (220 monomials).

Results (`mycheck.jsonl`, times and memory in `mycheck_time.txt`): **all 173 files accepted**: 870 certified cases in 274 gauges (of my 1,720
cases there), 435 keys of first gauges refuted, 8,816 chart boxes and leaf boxes, 300 cones (all I4), 270 tree nodes (split, cut, flip, 12
polynomial charts), 101 slack certificates (51 of them in frames, 50 without), 179,497,414 entries; at most 630 MB of memory; 4,912 s in all (the repository's
checker: 37,437 s and about 20 GB for 100854). The seven files of point (d): 112372 (4 cases, 72 boxes, 6 slack, split trees; 54 s),
324806 (2 gauges, 6 cases, 116 boxes, 12 slack; 83 s), 442903 (6 cases, 96 boxes and 2 cones, 29 slack; 157 s), 442904 (6 cases, 92 boxes and
2 cones, 23 slack; 154 s), 442909 (4 cases, 80 boxes, 11 slack; 98 s), 426822 (2 gauges, 8 cases, 156 boxes, 82 tree nodes with the 12
polynomial charts and 34 cuts; 117 s), 100854 (2 gauges, 4 cases, 339 boxes, 21,471,128 entries with cubic terms, 20 slack; 723 s).
My first run on 426822 stopped with a type error in my own polynomial-chart code (python-flint does not take Python fractions); after the fix the
file was checked again in full (the failed record is kept in `mycheck_bug_426822.jsonl`).

## Part E: the Lean link

- **Statements.** Read `planeG`, `cofR`, `XG`, `QR`, `termG` (same frame, same cofactor sign, same coefficient order, same A signs as my
  derivation), `TermPos` (strict for L, D, N, A; non-strict for R, S), `CaseRefuted`, `BCaseRefuted`, `SCaseRefuted` (Part A).
- **Is what Lean checked the JSON?** `lean_cmp.py` with my own token parser `leandig.cpp` (grammar of `export_cert_lean.py`) and a digest mode
  of my JSON splitter: for every entry list (cone, chart box, leaf box of a tree) the count and two 64-bit hash sums of canonical entry strings
  (term tokens | multipliers | numerator/denominator as given), matched by labels that contain the gauge, the case header (chamber, tau, bits),
  the cone matrix, the chart tree, the box bounds and the tree path. A case counts as "in Lean" only if all its entry lists are found with equal
  digests in the data modules. (A hash comparison, not a proof; a transcription error that changed any entry would show.)
- **Were the modules accepted?** The build log covers only 182 of the 362 data modules; the `.olean` files are the evidence: all 362 exist, but
  three (B107588, B289440, B324806) are older than their sources, which were regenerated on 22 December after the build. I re-ran Lean myself
  on the data modules, read-only (no `-o`, the compiled checker loaded as a plugin as Lake does), see `lean_rerun.txt`: re-run by me: 362 of 362 data modules, 362 accepted (3429 s, at most 2695 MB). A data module with one coefficient changed (C207192) and one with a box bound changed (B107588)
  are rejected by Lean.

## Part F: attempts to break it

- **Altered small files, both checkers** (`mutate.py`, `mutate.jsonl`): the 45 smallest files (mostly cone certificates), one change each of 12
  kinds (coefficient +1, x2, negated, an entry dropped or duplicated, a multiplier exponent, the sign of a row, a triple, a case dropped, tau,
  the chamber, the gauge): 535 altered files, **every one refused by my checker and by `prodverify.py`**, each for the expected reason.
- **Altered chart files, both checkers** (`mutate_charts.jsonl`): 13 files of 0.3 to 8 MB, 81 altered files (coefficient, entry dropped,
  beta, k, row sign, triple, tau, a box shortened): all refused by both. (Stopped after 81 to keep memory below my limit.)
- **Altered large files, my checker** (`mutate_split.py`, `mutate_split.jsonl`), made on the split files: on 112372 and 442909 the frame matrix
  B, the frame exponents W, the frame dropped, a slack box declared a plain identity, split axes exchanged, a coefficient of a plain box x 3/2,
  of a slack box x 1000; on 426822 the polynomial chart's G or phi, its w-region shrunk, a cut moved (in x and in w), a coefficient: 54 altered
  files, all refused except 6 changes of one entry of the frame matrix B.
- **Those frame changes** (`frame_test.py`, `frame_test.jsonl`; `repo_frame_check.py`, `repo_frame_check.jsonl`): any invertible B is a
  valid frame (q' -> q is a bijection for every y of the open box), so a changed B gives a valid certificate whenever the slack is still PSD in
  it. All frames of the class are B = rows (H3, H0, H4, H1) with weights w = (1, 1, 0, 1) on one axis, so changes that mix only rows of equal
  weight are constant congruences and must stay PSD. Of all 28 invertible one-entry changes of B in the 4 frame boxes of 112372, case 0:
  the 16 congruences are accepted; of the other 12, the 6 that add the weight-0 row into a weight-1 row are accepted and the 6 that change the
  weight-0 row are refused (slack not PSD). **The repository's `box_identity` gives the same 28 verdicts.** So the acceptances are correct
  verdicts on valid certificates, and the slack test is confirmed by two independent implementations.
- **Certificates offered for drawable arrangements** (`offer.py`, `offer.jsonl`): for each class member with a file below 25 MB, the three drawable
  arrangements that share the most of their six five-circle parts with it: 321 offers of 107 certificates to 245 drawable arrangements (11 offers
  to arrangements sharing all six five-circle parts, 32 five, 243 four, 35 three); **every one refused by both checkers**. Most fail because the certified case does not exist for the drawable arrangement; 24
  have matching case headers and fail only because some term is not a valid constraint there, i.e. it is the validity derivation that separates
  them.
- Unit tests of my slack routine (seven small polynomials: the three slack ones accepted, the four others refused); a Lean data module with
  one coefficient changed is rejected by Lean.

## Part G: what I took on trust

- **Software.** Python 3.13, python-flint 0.9 (FLINT, GMP) for the exact polynomial arithmetic of my checker, zlib, Apple clang. For the files
  confirmed as "lean+ab": Lean 4.34.1, its kernel, `native_decide` and the compiled checker library `libCircleCount_ProdCheck.dylib` (the
  soundness proofs are Lean's, I read only the statements).
- **Inputs outside this class.** The list of arrangements `data/arr_6.txt` (its codes are the definition of the 173 arrangements; the list itself
  was confirmed by the independent check) and the stored drawings (used only for the tests).
- **The orientation rules (Lemma 10.2).** I read the proof in `ORIENTATION_RULES.md` and found no error; the frame referee read it as well. All
  173 files use both rules. My implementation of the rules is my own; on real drawings the case of the drawing always passed it (16,642
  placements). This is a proof read by two referees plus tests, not a formal proof.
- **The frame referee (Section 10).** Their draft (`a6-verify/frame_qlp/REVIEW.md`, read on 29 December, 14:05) agrees with my reading of
  Section 10: correct, with wording points; constancy on the chamber proved; the repository's floating-point case data equal exact data at
  its sample points for all 120 chambers.
- **Hash digests** for the identity of the Lean data with the JSON (no collision assumed; 128 bits per entry list).

## Files in this folder

Programs (mine): `myarr.py` (arrangement data from a code), `myframe.py` (frame, cases, rows, orientation rules, keys), `myvalid.py` (validity
rules), `myterms.py` (term polynomials), `mycheck.py` (complete checker), `mycert.py` (access to split files), `jsplit.cpp` (streaming splitter,
digest mode), `digest.h`, `leandig.cpp` (parser of the Lean data modules), `mydraw.py` (true drawings in the frame), `share5.cpp` (five-circle
parts; uses `amap.h` copied from independent-check), test drivers `cmp_cases.py`, `check_terms.py`, `test_draw.py`, `lean_cmp.py`, `mutate.py`,
`mutate_split.py`, `frame_test.py`, `repo_frame_check.py`, `offer.py`, `orient_test.py`, scripts `run_*.sh`, `queue*.sh`, `summarize.py`, `make_confirmed.py`.

Outputs: `cmp_cases.jsonl` (case lists, keys), `check_terms.jsonl` (validity), `draw_test.jsonl`, `draw_test_extra.jsonl` (true drawings),
`mycheck.jsonl`, `mycheck_time.txt` (own checker; `mycheck_bug_426822.jsonl` is the first, failed run on 426822, caused by a type error in my
polynomial-chart code, fixed and re-run), `lean_cmp.jsonl` (Lean data = JSON), `lean_rerun.txt` (Lean re-run), `mutate.jsonl`,
`mutate_charts.jsonl`, `mutate_split.jsonl`, `frame_test.jsonl`, `repo_frame_check.jsonl`, `offer.jsonl` (breaking attempts), `confirmed.txt`, `cert_sizes.txt`, `share5.txt`, `near_drawable.json`,
`draw_selection*.json`, `offer_pairs.json`, `hdr/` (skeletons and term lists of all 173 files), `leanrun/` (the Lean mutation test).

