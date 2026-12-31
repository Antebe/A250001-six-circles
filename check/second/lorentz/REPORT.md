# Referee report: the class "lorentz" (paper Section 8)

> **Note.** This report was written by an AI agent (Claude) on 29 December 2026 and is kept as it was written; "referee" and "reviewer" mean that agent. It describes the proof as it was on that day: the gaps in the text that it lists are closed
> in the present paper. Names have changed: `a6-verify/...` and `independent-check/` are now `check/second/`, `src/` is `check/first/`, `certs/` is `proofs/`, `data/` is `arrangements/` and `drawings/`. Programs named here that do not exist in this
> repository were used for comparisons and tests on that day and were not kept; the tests that were kept are in `tests/`.

29 December 2026. Independent reviewer. I took no part in the original work. Everything I wrote or ran is in
`a6-verify/lorentz/`. I only read the repository: HEAD 60b7646. The certificates of the class, `lbfp_check.py`,
`bfp_signs.py`, `angdump.cpp` and the data are unchanged since the audit commit 4e32e01.

ROOT = `/tmp/six-circles`, REPO = `ROOT/six-circle-arrangements`.

## 1. Verdict

**Gaps that can be closed. I closed all of them here.**

* **The certificates are correct.** My own checker is written from the mathematics and uses no repository code.
  It confirms **116 of 116** six-circle certificates. That includes **all 99** that nobody outside the project
  had confirmed. It also confirms the 4 five-circle certificates (331, 356, 487, 648). It refuses none of them.
  Lists: `confirmed.txt`, `confirmed_5.txt`, `confirmed_previously_unconfirmed.txt` (the 99).
* **The gaps are in the text of Section 8, and none is fatal.**
  * Lemma 8.1(b),(c) carry the sign facts on which the whole method rests. They are stated only vaguely
    ("whose sign is given by the orientation ..."), and the paper does not prove them. It never says that (b)
    and (c) are governed by **one and the same** orientation sign, and without that "the signs are known from
    the map" is not justified. I give a precise statement and a proof in §3.2. I checked it with sympy and
    against true drawings: 3,991 labelled drawings, 95.8 million atom signs, 0 violations.
  * The text does not say how the orientation is normalised.
  * The list of rows in Section 8 leaves out three families that the certificates use.
  * It does not state the condition that a logarithm may only be taken of a non-zero number.
  * Several statements need a wording fix.
* **The checker `src/lbfp_check.py` is sound as far as I can tell.** I read it line by line and found no way to
  make it accept a false certificate.
  * It has two robustness weaknesses (§4): it accepts non-canonical atoms in two row types, and it does not test
    for zero in one row type. I prove both harmless.
  * No certificate needs them: my stricter checker accepts all 120.

## 2. The method, stated completely (my reconstruction from Sections 2 and 8)

**Objects.**
* c_k ∈ R^{3,1} is the unit vector of circle k. It satisfies <c_k,c_k> = 1 and D_k = {p : <p,c_k> < 0}.
* D_k is the side of curve k that does *not* contain the face to the left of dart 0. This is the program's
  version of "∞ in a chosen face".
* p_v is a future null vector of vertex v. Any positive scaling is allowed.
* Elements: 0..N-1 are the circles, numbered by smallest dart. N+v is vertex v.
* Atoms are the brackets [e1 e2 e3 e4] with e1<e2<e3<e4 (the determinant of the four vectors in this order) and
  the inner products <e,f>.

**Base table: the facts known from the map.**
* (I) Inner products:
  * <p_u,p_v> < 0 for u ≠ v, and <p_v,p_v> = 0.
  * <p_v,c_k> is = 0, < 0 or > 0 for v on, inside or outside D_k.
  * <c_k,c_k> = 1.
  * For non-crossing k ≠ m: <c_k,c_m> > 1 if the discs are nested, that is, if the faces show both side
    combinations (in,in) and (out,out). Otherwise <c_k,c_m> < -1.
* (R1) a, b are the crossings of i < j. Then [c_i c_j p_a y] = λ_a <p_a,y> with sign λ_a = σ·τ(a), where
  τ(a) = +1 iff circle i, run with D_i on its left, enters D_j at a.
* (R2) a, b, d lie on circle k. Then [p_a p_b p_d y] = κ <c_k,y> with sign κ = σ·cyc_k(a,b,d), where cyc = +1 iff
  a, b, d follow each other in the direction with D_k on the left.
* σ = ±1 is **one** sign for the whole drawing. σ = +1 iff the counterclockwise order of the code is the
  orientation of S² given by the outer normal (determinant in the coordinates x1..x4).
* Consequence: every bracket [c_i c_j p_a x] and [p_a p_b p_d x] has a known sign. The only exception is
  [p_a p_b p_d c_m] with m crossing k.
* WLOG σ = -1. The reflection x1 → -x1 keeps every inner product and every future null vector and changes the
  sign of every determinant. The certificates (`bfp_signs.py`) use σ = -1.

**Identities.** (d) For a 5-set X = {x0<...<x4} and an element y: Σ_r (-1)^r [X∖x_r] <x_r,y> = 0.

**Steps.** Suppose all terms of an identity but one are known, and the known non-zero terms all have the sign s.
Then the remaining term has the sign -s, or 0 if no known term is non-zero. If one factor of that term is known
and non-zero, this fixes the sign of the other factor.

**Leaf terminals.**
* *Sign contradiction*: an identity whose terms are all known, at least one non-zero, all non-zero terms of one
  sign.
* *Farkas sum*: rational μ (μ ≥ 0 on the rows > and ≥) with Σ μ·row = 0 identically and Σ_strict μ > 0. The rows
  are in x_a = log|a|:

  | row | statement |
  |---|---|
  | id | T+ stands alone in an identity and T- is another non-zero term: log\|T+\| - log\|T-\| > 0 if at least 2 other terms are non-zero, = 0 if exactly 1 is. "Alone" means T+ is the only term of its sign, or T+ is the only unknown term and the others are of one sign. |
  | norm | log <c_k,c_k> = 0 |
  | cross | log\|<c_i,c_j>\| < 0 for crossing i, j; only if <c_i,c_j> ≠ 0 |
  | noncross | log\|<c_i,c_j>\| > 0 for non-crossing i ≠ j |
  | Ptolemy (e) | log\|<a,c>\| + log\|<b,d>\| - log\|<a,b>\| - log\|<c,d>\| > 0 (also with ad, bc), for a, b, c, d in this cyclic order on one circle |
  | Gram (f) | log\|<p_a,p_b>\| - log\|[c_i c_j p_a p_b]\| ≥ 0 |

  Every atom of a row with μ ≠ 0 must be non-zero.

**The certificate.** A list of leaves, one per case of a split on atoms that the map does not fix. The cases must
cover all combinations of values -1, 0, +1.

**What the 116 certificates actually contain.**
* Every split is on some <c_i,c_j> of a crossing pair: 7,149 split values, no split on a bracket.
* 1,894 leaves. 42 end in a sign contradiction, the others in a Farkas sum.
* 944,043 steps.
* Rows with μ ≠ 0: id 109,932, norm 3,327, cross 2,569, noncross 1,132, Ptolemy 9, Gram 0. Lemma 8.1(f) is never
  used.
* Five circles: 26 leaves, 51 split values, 6 sign contradictions.

## 3. Sections 2 and 8: referee notes

Each gap is classified as **fatal**, **fixable** (with the repair, carried out when it is short) or **wording**.

### 3.1 Section 2

* **2.1, Moebius/Lorentz model: correct.**
  * I checked the criteria: |<c,c'>| < 1 crossing, = 1 touching, > 1 nested, < -1 disjoint or complements
    disjoint. I used the normal form c = (0,0,1,h)/√(1-h²), and §5 checks them on the drawings for every
    inner-product sign of the base table, 4.37 million comparisons.
  * *Wording*: the programs use "nested ⟹ > 1". That direction follows from the stated "if", because both lists
    of four cases are exhaustive and mutually exclusive. One sentence would say so.
* **2.2, Krupp equivalence.** Not used by this class.
  * *Wording*: the proof writes φ = Σ a_i ℓ_i without saying why every a_i ≠ 0. If a_i = 0, then φ vanishes on
    the line of the other two planes. That line meets the ball because the two circles cross, which is a
    contradiction.
  * *Wording*: the case "no common finite point" is only sketched.
* **2.3, openness / genericity.** Not used by this class. Every split has the three cases > 0, = 0, < 0, and the
  steps allow the value 0.

### 3.2 Section 8, Lemma 8.1

* **(a) Correct.** With p = (q,1): <p_u,p_v> = -|q_u-q_v|²/2 < 0.

* **(b) GAP, fixable; closed here.**
  * The proof shows only [c_i c_j p_a y] = λ_a <p_a,y>.
  * It does not say why λ_a ≠ 0. The reason: span(c_i,c_j) is spacelike, so c_i, c_j, p_a are independent.
  * It states without proof that the sign is "given by the orientation of the crossing", and that "λ_b has the
    other sign".
  * The statement does not say which orientation, or relative to what.
  * Above all, it does not say that one global sign governs every crossing and also (c).

  Precise statement, with σ as in §2:

  > **(b')** sign [c_i c_j p_a p_b] = -σ τ(a). Hence sign λ_a = σ τ(a), and λ_b = -λ_a.
  >
  > **(c')** sign [p_a p_b p_d c_k] = sign κ = σ cyc_k(a,b,d).

  *Proof.*
  1. λ_a <p_a,p_b> = [c_i c_j p_a p_b] = -[c_i c_j p_b p_a] = -λ_b <p_b,p_a>. So λ_b = -λ_a.
  2. SO+(3,1) keeps the determinant, the time direction, the orientation of S², "D on the left" and "enters".
  3. For (b'): SO+(3,1) is transitive on orthonormal pairs of spacelike vectors. So every crossing pair is
     equivalent to c_i = (0,0,1,0), c_j = (√(1-t²),0,t,0) with t = <c_i,c_j> ∈ (-1,1). Then circle i enters D_j
     at a = (0,-1,0,1), and [c_i c_j p_a p_b] = -2√(1-t²) < 0.
  4. For (c'): the stabiliser of c_k acts on the circle as the orientation-preserving Moebius group, which is
     transitive on positively ordered triples. Take the equator with D = {z<0}; its positive direction is
     decreasing longitude. Then
     [p(φ1) p(φ2) p(φ3) c_k] = -4 sin((φ1-φ2)/2) sin((φ2-φ3)/2) sin((φ3-φ1)/2), which is > 0 for
     φ1 > φ2 > φ3 > φ1-2π.
  5. If the map has the other orientation (σ = -1), "left" changes. Then τ and cyc change sign together. ∎

  Sympy check: `mine/sign_theory.py`, output in `out/sign_theory.log`.

  Why the coupling matters: the certificates survive only a *simultaneous* change of all bracket signs. If (b)
  and (c) had independent signs, the base table would be false for half of all drawings.

* **(c) Same gap as (b), fixable; closed by (c') above.** Also missing: p_a, p_b, p_d are independent, because
  three distinct null rays of the Lorentzian 3-space c_k^⊥ never lie in one plane.

* **(d) Correct.** This is Cramer's rule; it holds for all vectors, with no genericity.

* **(e) Correct.**
  * *Wording*: the inequality is homogeneous in each p, so it holds for every positive scaling, not only for
    p = (q,1).
  * *Wording*: the cyclic order of the map is the true order up to reversal, and reversal does not change the
    statement.

* **(f) Correct.** No certificate uses it.

* **The paragraph after the lemma.**
  * *Wording*: "all terms that are not zero have the same sign: a contradiction" should add "and at least one is
    not zero".
  * *Wording*: "a new sign" should add "if the other factor of that term is known and non-zero".
  * *Wording*: "stands alone" must also cover the case where the term is the only unknown one and the others have
    one sign. The checker uses this case.
  * *Fixable, closed*: the certificates also use **norm** (3,327 rows), **cross** (2,569) and **noncross**
    (1,132). Section 8 does not mention them. They follow from Section 2 and <c_k,c_k> = 1, so one sentence
    repairs this.
  * *Fixable, closed*: logarithms exist only for non-zero numbers. A row may be used only if all its atoms are
    non-zero in the case of the leaf. For **cross** this excludes the case <c_i,c_j> = 0, which the certificates
    do create. My checker tests the condition for every row with μ ≠ 0, and all 120 certificates pass.
  * *Wording*: the multipliers need to be non-negative only on inequalities.
  * *Fixable, closed*: the text does not mention the normalisation σ = -1 or the reflection argument.

* **"This excludes 116 arrangements of six circles and all four of five circles."** Confirmed (§6).

* **Examples.**
  * ex:N51 is not part of Section 8. It is an angle proof (Lemma 7.1(b)) for the five-circle arrangement 331.
    I checked its combinatorics with my own code. In arr_5[331] the triples (0,1,2), (0,2,3), (1,2,4), (2,3,4)
    pairwise cross and are NonKrupp, and their missing combinations give exactly the four printed inequalities.
    Their sum gives θ01+θ34-θ03-θ14 < -2, which is impossible. So the example is correct, given Lemma 7.1(b),
    which belongs to the angle referee.
  * ex:hand belongs to the tangent class; I did not examine it.
  * The appendix codes of 331, 356, 487 and 648 equal the lines of `data/arr_5.txt`.
  * The appendix list of the class equals `data/lorentz_nonreal_6.txt`. None of these indices is in
    `verified_6.txt` or in another class.

## 4. The checker `src/lbfp_check.py`, line by line

**Where its facts come from.** The checker takes all combinatorial facts from `angdump3`:
* C: the cyclic order with D_k on the left;
* X: the curves at a vertex;
* S: whether a vertex is inside a disc;
* T: whether curve k, run with D_k on its left, enters D_a at v;
* F: the side masks of the faces.

`angdump.cpp` derives these from the code:
* the face to the left of a dart is traced by cw(twin(d));
* the sides come from a search starting at face 0;
* T is the side bit of the face to the left of the outgoing dart.

**How I checked that derivation.**
* A fresh build of `angdump.cpp` gives byte-identical output to the stored binary.
* My independent re-implementation, `mine/arr.py`, agrees with `angdump3` on all 120 arrangements of the class
  and on 3,635 test arrangements (`out/cmp_dump.log`).
* Both agree with the true drawings (§5).

**Line by line.**
* **l. 30-44, base table.** `known_signs` (R1, R2 in `bfp_signs.py`) plus `ip_base`. Atom for atom, this equals my
  table of (I), (R1), (R2) with σ = -1: 1,466,279 atoms for the 116 arrangements and 12,340 for the four
  five-circle ones (`out/cmp_signs.log`). The relative sign of R1 and R2 in `bfp_signs.py` is the right one
  (§3.2).
* **l. 45-50, split atoms.** Only <c_i,c_j> of crossing pairs, in canonical form, or sorted brackets. Each must not
  be known already, and its value must be in {-1,0,1}. Correct.
* **l. 53-64, terms.** X is sorted, and the sign (-1)^i goes with the sorted bracket. This is Cramer's rule in
  sorted order. Correct.
* **l. 66-81, steps.** One unknown term; the atom is in it; the other factor is known and non-zero; the known
  non-zero terms have one sign. Correct.
* **l. 88-93, sign contradiction.** At least one term is non-zero. Correct.
* **l. 95-120, id rows.**
  * The dominant term must be alone, or the unique unknown term with the others of one sign. The minor term must
    be known, non-zero and of the opposite sign. The row is strict iff at least 2 other terms are non-zero, and
    an equation iff exactly 1 is. Correct.
  * A kind other than 0, 1 or 2 is silently treated as "≥". That is still true, so it is harmless.
* **l. 121-141, fam-3 rows.** norm, Gram and Ptolemy are correct.
  * **cross (l. 124)**: the checker does not test <c_i,c_j> ≠ 0 in the leaf. *Harmless.* Suppose the atom is 0 in
    a real configuration of the leaf. Then no valid id row contains it, and no other row type does either. Its
    coefficient therefore comes only from cross rows, all of one sign, and cancellation forces μ = 0.
  * **noncross (l. 125)**: non-canonical atoms such as ('I',3,1) or ('I',N+v,k) pass. "(3,1) not in crossing" is
    true even when 1 and 3 cross, so a *false* row can be written. *Harmless.* Such a key can never appear on the
    minus side of an accepted row: id, Ptolemy and cross rows use canonical keys, and the Gram minus is a
    bracket. Its total coefficient is therefore Σμ ≥ 0 and must vanish. The same holds for a non-canonical Gram
    plus atom ('I',N+b,N+a).
  * *Recommendation*: canonicalise atoms when the certificate is read, and test for zero in cross rows. My checker
    does both.
* **l. 143-150, the sum.** Exact `Fraction` arithmetic. The cancellation is checked for every atom, and the strict
  part must be > 0. Correct.
* **l. 152-159, covers.** Sound: a split atom must occur in every assignment of its subtree. It is not complete,
  but incompleteness only causes refusals.
* **l. 82-87, angle leaves.** These go through `angle_sign.py` and `check_cert.py`. No certificate of the class
  has one, and I did not review that path. My checker refuses such leaves.
* **Other points.**
  * A clash between rules raises an exception in `known_signs`, so a wrong map gives a crash, not an acceptance.
  * The certificate file is chosen by its name, and the `id` inside it is not compared. That is fine: a
    certificate is checked against the arrangement whose name it carries.
  * *Wording, Section 16*: the list "What has to be trusted" does not name `angdump3`. The checkers of the
    classes lorentz (and angle) depend on that C++ program. For this class it no longer needs trust: see the
    checks above and §5.

**A short certificate, written out.** `out/readable_605300.txt` gives the whole proof for 605300, one of the
arrangements of Felsner and Scheucher. It has 8 sign steps and a sign contradiction. It uses only R1 and the
inner-product signs, and each step deduces the sign of a bracket of four circle vectors (eight such brackets).
It can be followed by hand.

## 5. Derivation of the facts versus true drawings

Program: `mine/test_signs.py`. Log: `out/test_signs.log`.

**Test set.** 3,635 drawable arrangements: all 2,435 drawable ones whose index lies within ±15 of an index of the
class, and 1,200 random ones (seed 20261229).

**Method.**
1. Each drawing of `data/wit_6.txt` is read as exact dyadic rationals. Its map is built rigorously with
   python-flint arb at 256 bits. An order on a circle is accepted only when the balls are disjoint.
2. The drawing map is matched to the code by **all** map isomorphisms. That gives 3,991 labelled true drawings;
   orientation-reversing isomorphisms are included.
3. For each labelled drawing the true vectors are formed:
   * a circle with centre (a,b) and radius r gives c_k = ±(-a, -b, (1-K)/2, -(1+K)/2) with K = a²+b²-r²;
   * the sign is chosen so that D_k is the side without the face to the left of dart 0;
   * p_v = (2x, 2y, x²+y²-1, x²+y²+1).
4. These are compared with:
   * the side bit of every face for every curve (691,296 bits);
   * every atom of my base table and every atom of the repository's table (`angdump3` → `known_signs` +
     `ip_base`).
5. Inner products must agree exactly. Brackets must agree up to one global sign per labelled drawing.

**Arithmetic.**
* Determinants are float64 Leibniz sums with the error bound 1e-12·permanent(|M|). The true error is below
  4e-15·permanent. Where the float value is not clear (25,102 brackets), arb is used.
* Inner products are computed in arb.
* The 7,132,506 brackets that are 0 by theory (four points of one circle) are 0 within 1e-9 relative.

**Result.**
* 91,413,276 bracket comparisons and 4,366,346 inner-product comparisons: **0 violations, 0 undecided.**
* The global sign is the one my theory predicts in **3,991 of 3,991** labelled drawings. The prediction is
  σ_true = o, where o = +1 iff the isomorphism keeps the counterclockwise order of the plane, and it uses the
  fact that stereographic projection reverses orientation. This confirms (b') and (c') including the absolute
  sign.

## 6. My own checker

**Files.** `mine/arr.py` (the map from the code), `mine/signs.py` (base table from (I), (R1), (R2)),
`mine/check.py` (steps, terminals, rows, coverage).

**Independence.** No repository code is used. I follow the certificate *format* and its label conventions
(curve and vertex numbers, face 0), because the certificates refer to them.

**Differences from `lbfp_check.py`.**
* Atoms must be canonical.
* Every atom of a row with μ ≠ 0 must be shown non-zero.
* Coverage is tested by a complete search. It agrees with brute force on 3,000 random instances.
* "≥" is accepted for id rows. It is true, and no certificate uses it.
* Angle leaves are refused.

**Result** (`out/mine_check_6.log`, `out/mine_check_5.log`; 9 s):
* 116 of 116 six-circle and 4 of 4 five-circle certificates are confirmed.
* With the other normalisation σ = +1 all 120 are refused, as they must be
  (`out/mine_check_*_sigma_plus.log`). A certificate valid for either σ is a proof (§2).

## 7. Attempts to break it

### 7.1 Damaged certificates (`mine/mutate.py`, `out/mutate_6.log`, `out/mutate_5.log`)

**Kinds of damage (16):**
* change a multiplier (×2, +1, /3, negate, set to 0, +1/1000);
* drop a leaf;
* change a split value;
* change the sign of a step;
* drop a step;
* swap two steps;
* change an element of X in a step;
* change y in a step;
* drop a used row;
* change the kind of a row;
* swap plus and minus in a row;
* change an element of X in a row;
* replace an atom of a fam-3 row;
* change the contradiction identity;
* drop the last step before a contradiction;
* add a split on an atom that the map already fixes.

**Results.**

| | mutants | refused by both | accepted by both | accepted by mine only | accepted by the repository's only |
|---|---:|---:|---:|---:|---:|
| six circles (2 of each kind per certificate, seed 11) | 3,292 | 3,052 | 156 | 84 | 0 |
| five circles (4 of each kind, seed 7) | 232 | 206 | 18 | 8 | 0 |

I examined every accepted mutant by its type, and the contradiction one individually. Each of them is again a
valid certificate, so accepting it is correct:
* **swapped steps (79)**: the two steps do not depend on each other.
* **dropped steps (84)**: the step was not needed. Both checkers re-verify every step that remains.
* **changed identity (11)**: the new identity is another valid instance of (d) and gives the same deduction or
  contradiction. Example: 179028, leaf 9, X = (3,9,20,21,32), y = 2 has the term signs (+,0,+,+,0).
* **changed kind, accepted by mine only (92)**: in every case a fam-1 row was changed from > (62) or = (30) to ≥,
  with μ > 0. That is a true, weaker row, and the strict part stays positive. The repository refuses kind 2 for
  fam-1 rows by format.

Every damage that changes a number, a sign, a case or the coverage was refused by both checkers.

### 7.2 Certificates offered to drawable arrangements (`mine/flip_test.py`, `mine/offer.py`)

**Triangle-flip neighbours with the labels of L kept.**
* For every triangle of each of the 116 arrangements L, I flip the triangle. The labels of curves, vertices and
  darts stay the same.
* The repository's canonical form gives the index of the result. If that index is drawable, my geometry confirms
  that its stored drawing realises the flipped map.
* This gives 279 drawable neighbours of 113 arrangements, plus 16 neighbours of the four five-circle ones.
* These are the most dangerous test objects: they differ from L by one local event, and L's certificate reads on
  them with the same meaning.
* **All 295 were refused by both checkers** (`out/offer_flip_6.log`, `out/offer_flip_5.log`).

**Index neighbours.** Each of the 2,435 drawable arrangements with index within ±15 of the class was offered the
certificate of the nearest index of the class. **All were refused by both checkers** (`out/offer_near_6.log`).

### 7.3 The search program on drawable arrangements (`mine/run_search.sh`, `out/search_d0*.log`)

**Setup.** `hybrid2.py` (copied unchanged to `repo_run/`) was run with the production settings of
`src/lor_one.sh`: NOGP=1, LOCAL=3,4, depth 0, 400 nodes. These are the settings of all 120 certificates, which
split only on <c_i,c_j>.

**Arrangements.**
* the first 55 of the 255 drawable flip neighbours of §7.2, in index order;
* all other flip neighbours with at most 26 vertices;
* index neighbours with at most 26 vertices.

The vertex limit keeps one run under 1.4 GB (measured: 1.35 GB for V = 26). One run on V = 30 had reached 3.7 GB
when I stopped it.

**Result: 59 drawable arrangements, 0 certificates written.** Every run ended with "survivor at depth 0": a
case of the <c_i,c_j> signs in which no local LP is infeasible.

**Short of the requested 200.** I stopped the runs when my time ran out; the per-arrangement results are in
`tests/search/work_d0/*/result` and `out/summary_long_runs.txt`. The search takes 20-75 s per arrangement, and
large arrangements need more memory than the limit allows. §7.4 is the stronger test and covers 279
arrangements.

### 7.4 The rules on the true case (`mine/true_branch.py`, `out/true_branch_*.log`)

**Setup.** The search stops at its first surviving case, so §7.3 alone shows less than it seems. This test
closes that gap, for each tested drawable arrangement:
1. The labelled drawing is put into the normalisation σ = -1 of the certificates.
2. The true signs of all <c_i,c_j> are given to the repository's propagation `lbfp.analyse` (NOGP=1).
3. Every sign it knows afterwards, from the base table and from deduction, is compared with the drawing.
4. Every row of `lbfp.build_rows` is evaluated at the true values x_a = log|a| (unit c_k). This is the whole pool
   from which a certificate of the class draws its rows: id rows of all 5-sets and all y, norm, cross, noncross,
   Gram, and Ptolemy for all 4-sets on each circle.
5. Rows within 1e-9 of their bound in float64 are re-evaluated in arb.

**Result: 279 drawable arrangements** (`out/true_branch_flipnb.log`, `out/true_branch_random_part1.log`):
* all 255 drawable flip neighbours of §7.2, with V from 22 to 30;
* the first 24 of a planned 200 random ones. The rest was not run for lack of time.

Findings:
* no contradiction on any true case;
* 8,810,808 known signs, 5,547,710 of them deduced by the propagation, all true;
* 538,353,236 rows, all true at the true point. In the flip part alone: 480.9 M strict, 45.5 M equations, 3,466
  of type ≥, and 939,626 re-checked in arb.

**Why this is decisive.** Suppose a certificate were offered for one of these arrangements. One of its leaves
contains the true case. In that leaf, every split value, every base sign and every deduced sign is true. More
signs only enlarge the set of derivable rows. Hence every row or sign contradiction the leaf could use is among
the statements tested here, and all of them are true at the true point. So there is no sign contradiction, and
no Farkas sum: Σμ·row would be > 0 at the true point but ≡ 0.

Hence **no certificate that splits only on the <c_i,c_j>, as all 120 of the class do, can be accepted for any of
these drawable arrangements, by either checker.** A split on a bracket would add true knowledge that the test
does not cover. The rows derived from it would still be true if the rules are sound, and the test supports that
but does not prove it.

## 8. What I proved, tested and took on trust

**Proved by me:**
* Lemma 8.1 with the precise signs (b'), (c') and the coupling of their signs (§3.2);
* the reflection argument for the normalisation;
* soundness of every row family and of the leaf logic (§2);
* that the two weaknesses of `lbfp_check.py` cannot admit a false certificate (§4).

**Computed by my programs:** all 120 certificates are valid proofs in the sense of §2. This uses my checker and
exact rationals.

**Tested:**
* the base signs, as derived from the code by my program and by the repository's, against 3,991 labelled true
  drawings;
* the refusal of 3,524 damaged certificates and of certificates offered to 2,730 drawable arrangements;
* the search program on 59 drawable arrangements; 200 were requested and I stopped for lack of time;
* the rules of the search on the true case of 279 drawable arrangements.

**Process note.** Before 14:16 my true-case test and my search sometimes ran on arrangements with 30 vertices at
the same time. One search run measured 3.7 GB, so my memory limit of 3 GB was very likely exceeded at times.
After that I limited the search to arrangements with at most 26 vertices.

**Taken on trust:**
* Python and its `fractions` module; python-flint (only for the tests on drawings); sympy (only for
  `sign_theory.py`).
* That the codes in `data/arr_6.txt` and `data/arr_5.txt` are the arrangements meant. Their completeness is the
  enumeration, which was confirmed in `independent-check/FINDINGS.md`.
* The stored drawings, only as test data.
* The repository's canonical form, only to find the index of a flipped map. Its drawability is then confirmed by
  my own geometry.

**Not taken on trust:** `lbfp_check.py`, `bfp_signs.py`, `angdump3`.

## 9. Files and how to repeat

    cd ROOT/a6-verify/lorentz ; PY=ROOT/bin/python3.13 ; C=REPO/certs/lorentz
    $PY mine/check.py 6 -1 $C - < out/lorentz_ids.txt        # my checker: 116 certificates, 9 s
    $PY mine/check.py 5 -1 $C 331 356 487 648                # five circles
    $PY mine/sign_theory.py                                  # normal forms of (b'), (c')
    $PY mine/cmp_dump.py 6 < out/lorentz_dump6.txt ; $PY mine/cmp_signs.py 6 < out/lorentz_dump6.txt
    $PY mine/test_signs.py tests/test_ids.txt tests/test_wit.txt tests/test_dump.txt    # ~25 min
    $PY mine/mutate.py 6 out/lorentz_dump6.txt $C 2 11       # damaged certificates, ~25 min
    $PY mine/flip_test.py 6 $C tests/flip/six ; (cd tests/flip/six; seq 0 278 | ../../../repo_run/angdump3 6 > dump.txt)
    $PY mine/offer.py 6 $C tests/flip/six/data/arr_6.txt tests/flip/six/dump.txt tests/flip/six/cases.txt
    $PY mine/offer.py 6 $C REPO/data/arr_6.txt tests/test_dump.txt tests/near_cases.txt
    bash mine/run_search.sh tests/search_ids.txt out/search_d0.log 0 400
    $PY mine/true_branch.py tests/search_ids.txt tests/flipnb_wit.txt tests/flipnb_dump.txt

* `repo_run/`: unchanged copies of the repository programs, used only to run its checker and its search for
  comparison.
* `tests/`: the test inputs.
* `out/`: all logs.
