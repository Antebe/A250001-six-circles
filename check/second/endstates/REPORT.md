# Referee report: the end states of the class "keyflow" (fivept, touchpt, posit)

> **Note.** This report was written by an AI agent (Claude) on 29 December 2026 and is kept as it was written; "referee" and "reviewer" mean that agent. It describes the proof as it was on that day: the gaps in the text that it lists are closed
> in the present paper. Names have changed: `a6-verify/...` and `independent-check/` are now `check/second/`, `src/` is `check/first/`, `certs/` is `proofs/`, `data/` is `arrangements/` and `drawings/`. Programs named here that do not exist in this
> repository were used for comparisons and tests on that day and were not kept; the tests that were kept are in `tests/`.

Referee: a Claude agent (Anthropic), 29 December 2026, working only in `a6-verify/endstates/`. Repository read-only
(`six-circle-arrangements`, commit 60b7646). This is the part of Section 14 that `a6-verify/keyflow/REVIEW.md` left to the project's own code:
the proofs that the special end positions do not exist. All programs named here are in this folder, their outputs in `out/`.

## 1. Verdicts

* **fivept (5 states: 98346, 107525, 233621, 279344, 305384; 22 arrangements): complete.** I found no false step. The proofs existed only as
  docstrings, partly prose; they are now written out in `ENDSTATES.tex`, with charts, tables, arguments and identities.
* **touchpt / posit (24 states, 13 arrangements): complete.** Charts, facts, sign cases and all inequality proofs are confirmed by my own programs,
  which share no code with the repository. The result is stronger than the one the certificates claim: *no* position of six circles realizes one of the
  24 states (the repository shows this only for generic points of a component M and needs samples modulo a prime for it).
* No counterexample, no wrong certificate, no sign error in a fact. What was missing was exposition; the gaps and how they were closed are in section 4.

`confirmed_states.txt` lists the 5 + 24 states. That these are exactly the states used by the 35 key-flow certificates (22 + 13 arrangements) I read from
the files; that the last state of each chain or tree *is* the end state (renumbering, mirror image, triangles turned over) was checked by the other referee.

## 2. What I proved myself (written in `ENDSTATES.tex`)

(Section numbers as in `ENDSTATES_in_the_paper.pdf`, a copy of the paper with the new section.)

1. **Facts** (Section 17.2). Every inequality that is used holds strictly at every realization, at the degenerate position itself: minors, sides,
   second crossings, triple points in or outside of the ball, the relation "a = l b + future vector" on a line and its transitive closure ("causal"),
   crossing or not, discs without common points ("inner"), the cyclic order of three points on a circle, "future". The limit argument of `touchpt.py`
   (positions p_r -> p, >= turned into > by samples) is not needed. The unknown signs are treated by one lemma: there is one sign o' such that for three
   points in cyclic order on any circle c the form det[v, P1, P2, P3] is -o' times a positive multiple of h_c; the rule for the vector
   X(h_x, h_y, d) = o' m (d(E) L - d(L) E) follows by multiplying two determinants, and a version for touching circles as well.
2. **Charts of touchpt cover every realization** (Section 17.3). For each construction step the vectors are independent because four different points of the
   sphere are independent if some circle contains exactly three of them, or by a similar rule for tangents. My program tests this for all steps of all
   24 charts. The exceptions are proved separately: the basis in the states 6, 18, 24, 145 (all points can be moved freely on the sphere), one point in
   16, 19, 20 (it moves along its circle), a tangent in 12 (the result does not depend on the choice). So a realization can at most be changed a little.
   All parameters are only assumed different from 0 after a further small change, which is allowed because the facts are strict.
3. **The states with an equation** (6, 12, 13, 24, 63). The other factors of E are values of circles at points that are not on them, or q_ij, so the factor f is
   0 at every realization; and it can be solved for the parameter t, for 12 and 13 after a small change (dimension count; the contact point of two tangent
   circles is a simple critical point, so all other parameters can be varied freely).
4. **Every rule of posit** (Section 17.5), with the meaning "all statements speak about one point y"; the table of the pairs of restrictions with proofs.
5. **The five fivept proofs** (Section 17.6). They became shorter than in the docstrings, because I also use the sides of the crossings whose coordinates
   contain square roots, which the program does not use: case I of 233621 and the case k < 0 of 305384 do not occur, step 1 of 107525 is one line, and
   279344 needs no "causal" fact. Two of the 16 certificates are replaced by proofs by hand (279344_a, 107525_b). So 11 certificates remain
   necessary, and for 98346 the positivity of all coefficients of four polynomials.

## 3. What my programs confirm

* `check_touch.py`: **24 of 24** touchpt states (also the unused 126, 154, 164), 16 s. For each: the chart rebuilt from the list of steps, the reasons for
  independence, all facts as polynomials, the enumeration of all signs (one case left, two for state 5; names and signs agree with the certificates), the
  proof tree of every lemma (3,158 lemmas in the 24 files) with my own implementation of the rules (`refute.py`), the final contradiction.
* `check_five.py`: **5 of 5** fivept states, 50 s. The facts leave exactly one case of signs; every inequality used in the repository's proofs is a fact
  (same sign for all parameters of the case); all identities; the 16 certificates; the substitution of 98346 (my own elimination order, four
  polynomials with 297,896, 855,341, 233,662 and 581,123 coefficients, all positive).
* `tex_formulas.py`: 46 displayed formulas and identities of the text, typed again. `text_sides.py`: 88 statements about sides that the text reads from the tables.
* `compare_repo.py`, `compare_five.py`: my facts are the repository's facts. touchpt: for all 27 states compared the same facts, the same irreducible
  factors, unknown signs and signs. fivept: all facts of the repository are among mine (1,174 facts, compared by exact signs at 60 to 300 random parameter values); I have in addition "order", "future", "inner".
* `cross_flint.py`: the polynomial arithmetic of FLINT on which this rests, tested with Python integers modulo 2^127 - 1: the 16 certificates term by term,
  18,580 factorizations.

Only the labelling of the arrangements is taken from the repository (its program angdump4, once, `dump_maps.py`); all 26 maps were compared with
`data/arr_6.txt` by canonical forms. The certificate files and the table STATES of `fivept.py` are data.

## 4. Gaps and remarks

| # | where | what | class |
|---|---|---|---|
| E1 | fivept | proofs only in docstrings | exposition, **closed** (`ENDSTATES.tex`) |
| E2 | touchpt | charts, facts and the reason why "generic" is enough only in a docstring | exposition, **closed**; genericity and samples are not needed |
| E3 | `fivept.proof_305384` | "because 4 and 5 do not cross" -- they cross (known). The inequality used, k^2 > 4h, is the right one | wording |
| E4 | `fivept.proof_279344` | "0 and 3 do not cross: g^2 > 4bB" -- they cross (new). The code uses the right sign | wording |
| E5 | paper, 14.4 | the last item lists closings by "a non-negative combination of the facts" and by "a linear combination in the logarithms". Neither the certificates nor `posit.py` have such steps: a branch closes only by contradicting signs. The use of lemmas (all facts but one true, so the last one is false) should be named | wording |
| E6 | paper, 14.2/14.3 | the lists of facts omit "future" (sign of Q(X_t, V_i)) and the relation between the signs o and o' | wording |
| E7 | touchpt lemma 8 (not used) | my stronger statement does not cover it: E has a second factor that may vanish | none |

Nothing in the repository has to be changed for the proof to be valid.

## 5. Attempts to break it

* **Facts at real degenerate positions.** Random planes with a random sphere through the triple points and touching the lines (`test_facts.py`):
  15,457 positions with up to five triple points and contacts, 4,576,397 facts evaluated with 50 digits, **0 wrong** (596 more positions undecided).
  Random parameters of my charts, half of them moved close to the end states (`test_charts.py`): 3,840 positions, all with different states,
  1,172,758 facts as exact rational numbers of the chart polynomials, **0 wrong** (381 more undecided). The nearest positions satisfy all but one of the inequalities of an end
  state (states 3, 6, 16, 19, 20, 24, 33, 158, 165). So the derivation, the sign conventions and the charts agree with reality.
* **Certificates offered for existing states** (`forge_states.py`): 360 states that exist, next to the 24 end states (up to 152 of 153 inequalities): refused
  360 of 360 times by my checker, 225 of 225 by the repository's.
* **Damaged certificates, touchpt** (`forge_touch.py`): 2,048 certificates with one random change (25 kinds) for my checker, 548 of them also for the repository's.
  Mine accepted 367, and I looked at what these are; none is a wrong proof:
  * 309 are changes in the inequality proofs. 288 of them change no statement (an unused or additional entry, a shorter list). 21 change the statement of a lemma (22 lemmas), which is
    still proved; a longer search for a common point of its facts, evaluated in exact arithmetic, found none (`exact_changed.py`).
  * 49 are changes of a chart step that describe the same chart: 47 times the list of free places of a circle with three conditions, which has no meaning, twice the same vector written
    in another way.
  * 7 are changed keys. They belong to the 16 changed keys below for which the certificate really proves that the neighbouring state is impossible.
  * 2 are changes of the entry for the equation: once the random value was the old one; once (state 63) the equation is solved for the other parameter of the same circle, which gives the
    same polynomials. All other changes of this entry are refused (`tmp/solve_all.py`, every single change tried).

  Of the 548, mine accepted 93 and the repository's 75, and it accepted none that mine refused. The 18 differences: 11 times the list without meaning, which it refuses for form, and 7 checks
  that were stopped after 60 s (35 in all). In the first search three points had positive margins of the size of the rounding errors (below 1e-14); in exact arithmetic each violates a fact
  (`exact_case.py`).
* **Damaged certificates, fivept** (`forge_five.py`): 360; the same 103 accepted by both. They are correct: the sum is computed exactly and still has no positive coefficient.
* **Neighbouring states**: one sign of the key or one side changed. Of the 24 x 14 keys 34 give a consistent state; the certificate still works for 16 of them. Of the
  changed fivept states 7 are consistent, my proof still works for 2. For none of the 18 a solution was found, and the 2 changed states that do exist were refused.
* **Search for a counterexample** (`search_points.py`): maximize the smallest normalized margin of all inequalities of the case, 3,000 random starts for each of the 36 sign
  patterns of the 29 states: **no solution**; the best margins are negative (between -3.5e-6 and -0.39; close to 0 only near degenerate limits). Control: the same search on
  145 existing states next to them found a solution for all 145, from 4,341 of 4,350 starts.
* **The rules** (`test_pairs.py`, `test_refute.py`): the formulas for the nine kinds of pairs with 40,000 exact random instances each: 0 false; eliminations and
  additions at 13,400 random exact points: 95,000 derived statements, 0 false. All 18 deliberately wrong rules were noticed (a 19th change, leaving out the last alternative for the pair right/left, turned out not to be wrong: this alternative cannot be true).
* The inequalities proved by hand at 40,000 exact points each (`test_hand.py`), the last step of 98346 at 20,000 (`test_98346.py`): 0 false.

## 6. What I took on trust

* FLINT, numpy, mpmath, Python (FLINT cross-checked as described).
* That the end states are the ends of the chains and trees (the other referee's `same_state`), and everything else in Section 14.
* angdump4 for the labelling (validated).
* The 11 certificates and the four large positive polynomials are verified by computer only; they are too large to be read.

## 7. What I did not do

* No second, different proof of the 3,158 inequality lemmas; I checked the given trees with my own implementation of the same rules.
* The damage test for the repository's checker was stopped at 548 changes, because it needs up to a minute for some states.
* The unused end states 8, 126, 154, 164 are not part of the verdict (126, 154, 164 pass).
* `ENDSTATES.tex` was compiled inside a copy of the paper (`build_tex.sh`, `tmp/texbuild/main.pdf`); I did not edit the paper.

## 8. Files

| file | what |
|---|---|
| `ENDSTATES.tex` | the proofs, a fragment to be put after Section 14 (made by `make_tex.py` from `tex/part1..5.tex` and tables generated from the data) |
| `confirmed_states.txt` | the confirmed states |
| `arr.py`, `facts.py` | arrangements and states; the facts (combinatorial part) |
| `chart.py`, `system.py`, `refute.py`, `check_touch.py` | charts, polynomials and cases, the inequality rules, the check of the 24 states |
| `five.py`, `check_five.py` | charts and check of the five states |
| `dump_maps.py`, `data/` | the labelled arrangements and the states; `data/sha256.txt`: checksums of the reviewed programs and certificates |
| `geom.py`, `test_facts.py`, `test_charts.py` | real positions in multiple precision and the tests at them |
| `search_points.py`, `forge_touch.py`, `forge_states.py`, `forge_five.py`, `exact_case.py`, `exact_changed.py` | attempts to break it |
| `test_pairs.py`, `test_refute.py`, `test_hand.py`, `test_98346.py`, `cross_flint.py` | tests of the rules, of the hand proofs, of the arithmetic |
| `compare_repo.py`, `compare_five.py` | comparison with the repository's facts (the only programs besides the forgeries that import the repository) |
| `tex_formulas.py`, `text_sides.py`, `build_tex.sh` | checks of the text |
| `ENDSTATES_in_the_paper.pdf` | the paper with the new section after Section 14, compiled here |
| `out/chart_reasons.txt` | for every step of every chart the reason why its vectors are independent |
| `tmp/` | small scripts for single questions (changed keys, mutations of the rules, tables, comparison of the faces with the other referee's `kf.py`: 26 maps, 758 faces, no difference) |
