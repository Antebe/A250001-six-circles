# Referee report: the projective frame (paper Section 10) and the class qlp

> **Note.** This report was written by an AI agent (Claude) on 29 December 2026 and is kept as it was written; "referee" and "reviewer" mean that agent. It describes the proof as it was on that day: the gaps in the text that it lists are closed
> in the present paper. Names have changed: `a6-verify/...` and `independent-check/` are now `check/second/`, `src/` is `check/first/`, `certs/` is `proofs/`, `data/` is `arrangements/` and `drawings/`. Programs named here that do not exist in this
> repository were used for comparisons and tests on that day and were not kept; the tests that were kept are in `tests/`.

Referee: Claude (Anthropic model), working alone in `ROOT/a6-verify/frame_qlp/`, 29 December 2026. Repository read at commit 60b7646
(working tree; the files read here are unchanged in it). ROOT = `/tmp/six-circles`.
Nothing outside this folder was written (the repository's Python code was run with `python -B`, no bytecode written), except one
temporary list in /tmp that was created and deleted in the same command.

## Verdicts

**Frame and case list (Section 10.1-10.3, `pcert.cases`, `chi.cases`, keys): gaps that can be closed; all of them are closed here.**
No fatal gap, no counterexample. Closed: (W4) the certificates use rows Q(P + wR) > 0, w in {1/4, 1, 4}, on lines of non-crossing
pairs that the paper does not list (438 uses in the qlp files); they are valid by Lemma 10.1(a). (G1, trust item 4 of Section 16.4)
the combinatorial data of a chamber are constant on it (proof in 2.2) and the program's floating-point data at its own sample points
equal the exact data for all 120 chambers x 15 lines. (G2, trust item 3) the case list was produced by one function for search and
check; my independent program gives the identical cases, rows, orientation verdicts and keys on 738 (arrangement, gauge) pairs of the
five frame classes and 132 drawable neighbours, and 4,420 real drawings (17,680 cases, both normal forms, two gauges) lie in cases of
both lists with every row satisfied exactly. (W6) the boundary-of-cones argument needs one more sentence. The rest is wording (W1-W3,
W5, S1, S2). Not covered by any class member and therefore tested only on drawings: the "bits" branch (pairs separated by all four
other circles). A finding about the search tools, not about the proof: the float LP `pcert.certify` reports "certificates" for cases
that contain a real drawing (9 of 200 drawable neighbours; near-identities with exact residual 1e-9..2e-7, section 6.3), so only exact
checks may be trusted, and both checkers are exact.

**Class qlp (66 arrangements): complete.** My own checker confirms **66 of 66** certificates (`confirmed.txt`): every case of my own
enumeration is certified (290 cases, 3,974 cones, 1,162,894 terms), every row used is a valid inequality by my own derivation, every
identity holds in exact arithmetic over my own frame, the cones cover each chamber. 15 of the 66 need the orientation rules of 10.2,
whose hand proof (ORIENTATION_RULES.md) I checked and tested (20,300 random sphere configurations, 208,142 triples of real drawings);
the other 51 need no orientation rule. The repository's checker also accepts all 66 here. Damaged certificates and certificates
offered to 281 drawable neighbours are refused by both checkers (section 6).


## 1. What was read

- Paper: Section 2 (`paper/s2.tex`), Section 10 (`paper/s6.tex` lines 1-55), Section 16 (`paper/s7.tex` from line 97).
- `src/work_qlp/ORIENTATION_RULES.md` (hand proofs of the two orientation rules).
- Code, line by line: `src/work_qlp/qverify.py`, `qlp.py` (`tdata`, `geom`), `pcert.py` (`Frame`, `describe`, `cases`, `vec_poly`),
  `chi.py` (`coherent`, `triples`, `passes_exact`, `cases`), `subdiv.py` (`SFrame`, `split`), `exact.py` (`check`), `ckey.py`,
  `prodverify.py` (`case_key`, `verify_part`, `verify`), `src/hyp_lp.py` (`blocks`), `src/angdump.cpp`, `src/arrlib.h`
  (`from_code`, `curves`, `face_of_dart`).

## 2. Referee report on the mathematics

Classification: **fatal** (the step is false or the gap cannot be closed), **fixable** (a real gap; repair stated, and carried out
here when short), **wording** (the statement is right but imprecise or incomplete as written).

### 2.1 Section 2

- *Lorentz model, crossing criteria.* Correct. I checked the inner-product criteria (cross iff |<c,c'>| < 1, nested iff > 1, disjoint
  iff < -1) on coaxial caps, where <c,c'> = (1 - t t')/sqrt((1-t^2)(1-t'^2)) and (1 - t t')^2 - (1-t^2)(1-t'^2) = (t-t')^2;
  the general case follows by Lorentz invariance.
- *Krupp / NonKrupp, proof of the equivalence.* Correct. **Wording:** the proof writes phi = sum a_i l_i and uses "the octant where
  a_i l_i >= 0 for all i"; this is one octant only if all a_i != 0. That holds: if a_i = 0 then phi vanishes on the line of the other
  two planes, which meets the open ball (the two circles cross), contradicting phi < 0 on the closed ball. One clause.
- *Openness / genericity.* Correct; used below for "any four planes independent", "0,a,b,c,d pairwise different", "no triple point on
  the sphere", "no tangency".

### 2.2 Section 10.1: frame, chambers, cases

- *Normal form.* Correct. **Wording (W1):** the forms H_i are given only up to non-zero factors; reaching H_0..H_3 = coordinates,
  H_4 = (1,1,1,1) needs factors c_m that may be negative (c = coefficients of H_4 in H_0..H_3), and tau is defined with respect to
  the rescaled forms. **Wording (W2):** H_5 is also only determined up to a factor, so every drawing has two normal forms,
  (order, tau) and (reversed order, tau with tau_5 negated), and lies in two cases. Both are enumerated, so this is harmless, but
  "Each drawing lies in one of them" should read "in (at least) one"; it also explains why every qlp file has an even number of
  cases (28 files with 2, 20 with 4, ..., one with 20). I checked on real drawings that both normal forms are in the lists (section 4).
- *Triple points.* **Wording (W3):** the sign of X_abc is not fixed in the paper. The code uses h(X_abc) = det[h, H_a, H_b, H_c]
  for every form h (the vector of signed 3x3 minors of the sorted triple). The sign matters for reading the certificates, not for
  validity.
- *Lemma 10.1 (inequalities of a case).* (a)-(d) are correct, with the proofs given: (a) a line that misses the closed ball carries a
  positive definite restriction of Q (Q cannot be negative definite on a plane, signature (3,1)); (b) the future part of
  {Q < 0} on Pi is the convex open angle between the future null vectors of v and v', and a line H_k = 0 of Pi passes through it
  iff H_k changes sign between them; (c) the convex angle lies in the common sector, so some P + lam R (lam > 0) is in it, and
  Q(P,P), Q(R,R) > 0 force Q(P,R) < 0; (d) reversed Cauchy-Schwarz in one nappe.
  The statement in (b) "for k in K one of +-X_ijk, given by the signs, is future" means: when |K| < 4 exactly one of the two arcs
  between the two sectors crosses |K| rays (the shorter arc crosses distinct lines only, the other more than 4 rays), and those are
  the future vectors; when |K| = 4 the sectors are opposite and both arcs cross 4 rays (the bit). I proved this parity statement; it
  is what `describe` implements (`ins = f if len(f) == len(K) else b`).
- *The rows.* **Wording/fixable (W4), closed:** the paper says the rows are s Q(X,Y) > 0 "where X,Y are triple points or vectors
  P + lam R". The program uses, besides these, the rows Q(P + wR, P + wR) > 0 for consecutive rays P, R of a line of two circles
  that do not cross, with the fixed weights w in {1/4, 1, 4} (`NCW`, stored in every file as "ncw"). They are valid by (a)
  (Q is positive definite on the whole plane Pi, and P + wR != 0), but are not mentioned. Complete list of the rows of a case, all
  valid by the lemma: Q(X,X) < 0 for the triple points inside; Q(X,X) > 0 for those outside; for a crossing pair with K empty
  Q(P,R) < 0 and Q(P + lam R) < 0 with one new parameter lam per pair; Q(u,w) < 0 for all pairs of future vectors (inside triple
  points with their future sign, and the points P + lam R); for non-crossing lines Q(X,X) > 0 for its four triple points and
  Q(P + wR) > 0 as above. My checker accepts exactly these (section 5, rules a-f). In the 66 qlp certificates the w-rows are
  used 438 times (rule d of my checker), so the gap is not only one of exposition.
- *Cases and completeness.* Correct: a generic drawing has a normal form, a chamber, tau (tau_0 = +1 by naming the nappe), and for
  every pair with |K| = 4 a determined arc; for this case all sectors exist and all rows hold. **Wording (W5):** the program drops a
  case for two more reasons, both justified but not stated in 10.1: (i) a triple point that would be future on one of its three lines
  and past on another (a triple point has one future representative), (ii) the orientation rules of 10.2 when the file asks for them.
- *Constancy on a chamber (trust item 4 of Section 16.4).* **Fixable, closed by a proof here:** the cyclic order of the eight rays
  +-X_ijk on a line L_ij and the sign vectors of its sectors are constant on the open chamber. Proof: in the coordinates
  (H_k1, H_k2) of the plane Pi_ij (k1, k2 two of the other planes) the rays are +-(det[H_k1,H_i,H_j,H_k], det[H_k2,H_i,H_j,H_k]) up to
  one sign per k, continuous in g; two lines of Pi_ij coincide iff the minor det[H_i,H_j,H_k,H_l] vanishes, which never happens in the
  open chamber (every minor is +-1 or +-(a sum of consecutive gaps)); the chamber is connected; hence no ray can pass another and the
  cyclic order is constant. The sign of H_m on a sector is the sign of H_m at the sum of its two boundary rays, again a non-vanishing
  continuous function. Same for the signs of the 4x4 minors used by the orientation rules and the keys. So one exact evaluation at one
  interior point decides everything; the floating-point evaluation of the program was compared with an exact one at its own sample
  points for all 120 chambers (section 4.2): identical.

### 2.3 Section 10.2: orientation, and ORIENTATION_RULES.md

- *Lemma 1 (one disc).* Correct. Non-vanishing: for x x y y z z three concurrent lines through a point outside the closed disc (or
  parallel) would have a middle chord separating the other two, which the pattern excludes; the common point cannot be on the circle
  (six different ends) or inside (disjoint chords). For x x y z y z the common point would be the crossing of y and z inside the disc,
  so x would cross y. Constancy of the sign by connectedness of the configurations of six points with a given pattern. I recomputed the
  example: lines r - n_i.(xi,eta), n at -90, 30, 150 degrees, r = 0.9: corners at distance 1.8 (pattern R1); circle of centre (0,1/2),
  radius 3/2: the corner (0, 1.8) of y, z is inside (distance 1.3), the corners (+-1.5588, -0.9) outside (distance 2.095), pattern
  x x y z y z read counterclockwise, f_y and f_z positive at the ends (+-0.539, -0.9) of x; det = r * 2 * area > 0. Correct.
- *Lemma 2 (all discs together).* Correct. I redid the step that the paper only sketches: with a basis (e_3, e_0, e_1, e_2) of R^4,
  e_0, e_1, e_2 spanning the plane of c with (e_1, e_2) counterclockwise for the orientation of c and e_3 on the positive side,
  det[tau_c H_c, f_x, f_y, f_z] * det(e_3, e_0, e_1, e_2) = tau_c H_c(e_3) * det_3(f restricted) > 0, so the sign is the sign of
  det(e_3, e_0, e_1, e_2), a continuous non-vanishing function on the connected set of oriented caps.
- *Lemma 3 and the rule.* Correct. The sign bookkeeping O * u_c * a_i a_j a_k * tau_c tau_i tau_j tau_k * sign det = eps: reversing
  the reading direction reverses both patterns (an odd permutation of (x,y,z)), so O picks up u_c and the orientation sign of the
  homeomorphism; changing all tau changes nothing. Since `angdump` writes every curve with its disc on the left, `coherent` always
  returns u = +1 when it returns at all (true in all 738 tests); it returns None for some drawable arrangements (a curve whose only
  crossings are with one other curve), and then `chi.cases` stops with an assertion: a refusal, never an acceptance.
  My implementation does not use `coherent`; it reads the patterns along the map's own orientation.
- *The paper's version (Lemma 10.2).* Correct, but the proof in the paper is a sketch; ORIENTATION_RULES.md is the proof. **Wording.**
- Tests. Monte-Carlo (`orient_mc.py`): 20,300 random configurations of six caps on the round sphere with random chosen sides,
  13,723 R1 and 105,242 R2 triples, one sign throughout (no maps involved). On the 4,420 real drawings of section 4.3 the rules hold
  for the exact determinants in the frame: 208,142 triples.

### 2.4 Section 10.3: keys, Lemma 10.3

Correct. The key (signs of the 15 minors of the oriented forms tau_i H_i, circle labels, up to one common sign) does not change when
the other nappe is called future (four factors tau), when H_5 is replaced by -H_5 (tau_5 H_5 unchanged), or under positive rescaling;
a change of coordinates multiplies all minors by the sign of its determinant, hence "up to a common sign". A drawing has one key and
lies in every gauge in a case with that key, so Lemma 10.3 holds (a key absent from a gauge's enumeration has no drawing). I compared
the key of every one of the 7,074 enumerated cases (section 4.1) with my own computation, and the key of every real drawing with
the key of its case.

### 2.5 Section 10.4: linear certificates

Correct. A non-zero polynomial with non-negative coefficients is positive at positive g', lam, so the identity contradicts the rows.
**Wording (W6):** "the drawings of a case form an open set, so if there is one, there is one in the interior of a cone" needs that the
set of gaps of these drawings is open; it is, because moving plane 5 alone (the frame is fixed by planes 0-4) changes (a,b,c,d), and
with it g, in every direction, and drawings form an open set. One sentence.

## 3. Review of the checker and of the case enumeration (code)

**`qverify.py`** checks what the argument of 10.4 needs, and nothing it does is unsound:
(i) the cases are enumerated from the arrangement alone (`pcert.cases`, or `chi.cases` with the rule level stored in the file) and must
equal the file's cases in number, order and (order, tau, bits, number of rows, number of lens parameters); (ii) per cone: M with non-negative Python int
entries (the shape is not checked; a wrong shape raises an exception in `SFrame`, so the id is not verified); every term (m, mu, c): m a row index of a strict row (sign +-1), mu a sorted list of (variable, exponent >= 1)
with variables < 4 + nlam, c a rational; `exact.check` requires every c > 0, at least one term, and the identity with Fractions,
re-deriving the 10 coefficient polynomials of every row from the descriptor and the symbolic frame of the cone (`subdiv.SFrame`:
H_5 with g = M g'); (iii) the cones must contain the leaves of the bisection tree of `subdiv.split` (longest edge of the normalised
generators; `vsplit` variant), only tree nodes count, so extra or singular matrices are harmless.
Points that do not affect soundness: a `chi` value other than 0 and 2 (e.g. 3 or -1) is treated as rule R1 (sound), any true `vsplit` value selects the
variant (sound: both rules are bisections); the result depends on environment variables, but every deviation I found leads to a
refusal, not to an acceptance: `NCW` must equal the file's value, `VERT`/`RCS` are asserted off, `NCS` would add rows (row count
mismatch), `OUTER` would change the discs used by `angdump` (case mismatch).

**The enumeration** (`hyp_lp.blocks` -> `angdump.cpp` -> `qlp.tdata` -> `pcert.cases` -> `pcert.describe` -> `qlp.geom`, filtered by
`chi.passes_exact`): read line by line; the logic is the one of Lemma 10.1, and my independent implementation agrees with it on every
tested input (section 4). Details checked: `angdump` sides by BFS from face 0, discs = sides without face 0, curves listed with the disc
on the left (same as my reading of the code format); `describe` takes the sector of each vertex from the sign vector tau*side, the short
arc for |K| < 4 and the bit for |K| = 4, rejects a triple point future on one line and past on another, and de-duplicates rows by
(sign, {vector, vector}); lam gets a new index per lens pair (`li += 1`); `qlp.geom` sorts rays by float angle in an SVD basis of each line;
the sign of a ray against X_tri is robust (the vectors are parallel; |cos| = 1 in all 1,800 lines). `chi.triples` reads patterns of length
3 (R1) and 5 (R2, the two entries after the adjacent pair), O as the parity of the pattern against the sorted labels, a_t from the first
vertex of the chosen chord; `passes_exact` evaluates the 4x4 minors exactly at g = (1,2,3,5).

**Weaknesses of the code (no effect on the 66 files, but reported):**
- C1. The case list rests on floating-point geometry at one random point per chamber (`np.random.default_rng(0)`, uniform in [0.5,2]^4).
  Closed for all uses of `pcert.cases`: the float data at exactly these points equal my exact data for all 120 chambers (the frame does
  not depend on the arrangement), smallest angle between neighbouring rays 0.0485 rad.
- C2. `chi.coherent` returns None when some curve crosses only one other curve; `chi.cases` then stops with an assertion (refusal).
  It never happens for the 357 arrangements of the frame classes (u = +1 for all six circles in all 738 gauges tested); it happens for
  226 of the 3,600 sampled drawable arrangements, each of which has a curve that crosses only one other curve.
- C3. The same function produces the cases for the search and for the checkers (Section 16.4, item 3). Closed by my independent program
  (section 4.1).


## 4. My own frame program, and the comparisons

### 4.0 The programs (all in this folder; mine unless stated)

| file | what it does |
|---|---|
| `arr.py` | reads a code of `data/arr_6.txt` (darts, curves, faces, sides from face 0, vertex side vectors, curves run with the disc on the left) |
| `frame.py` | Section 10.1 from the paper: planes of a chamber, triple points, exact cyclic order of the eight rays on each line (coordinates (H_k1, H_k2) of the line, exact angle comparison), sector sign vectors, all cases (order, tau, bits) with their constraints (future triple points, outside triple points, lens sectors, non-crossing lines), the rows of a case, the orientation rules R1/R2 read along the map's own orientation, the keys |
| `drawing.py` | a stored drawing as a map (uses the reusable `independent-check/geom.py` for rigorous crossing orders) and a map isomorphism onto the code |
| `reality.py` | puts real drawings into the frame exactly (rationals), finds their cases, checks membership and every row |
| `mycheck.py` | my checker for the linear certificates (section 5) |
| `orient_mc.py` | Monte-Carlo test of the orientation lemma on the round sphere, no maps |
| `reality_mut.py` | sensitivity test: deliberate errors must be caught by the reality test |
| `flips.py`, `nbr.py` | triangle-flip neighbours of the class members (canonical forms by the independent `tool.cpp`, compiled here as `tool`) |
| `breakit.py`, `run_breakit.sh`, `run_qverify.sh` | damaged certificates, certificates offered to drawable neighbours, runs of both checkers |
| `repo_dump.py`, `repo_reality.py`, `repo_geom.py`, `repo_lpsearch.py` | run the REPOSITORY's code unchanged (the object under test) and write its output for comparison |
| `compare.py`, `geomcheck.py` | compare the repository's output with mine |

### 4.1 Case lists, rows, orientation verdicts, keys (`compare.py`, output `compare_all.jsonl`)

738 (arrangement, gauge) pairs: all 357 arrangements of the frame classes (qlp 66, prod 173, tangent 65, collapse 18, keyflow 35) in the
identity gauge, and 381 further gauges: every non-identity gauge found in the head (200 kB) of each prod and collapse file and in the
whole tangent and keyflow files (124 + 11 + 79 + 35 distinct), and two random gauges for each qlp member (132).
For every pair the repository's `pcert.cases` (with `chi.passes_exact` for R1 and R1+R2, `prodverify.case_key`, `ckey.key`) was
transcribed (`repo_dump.py`) and compared with `frame.cases`.

**Result: no difference at all.** 7,074 cases, the same set (matched by chamber, tau and the future triple points); the same rows in
every case (885,716 rows, canonical form up to positive factors and the joint sign of a bilinear row; lens vectors as unordered pairs
of their two rays); the same verdict of R1 and of R1+R2 in every case (2,162 and 2,894 cases dropped); the same key (both functions);
the same number of lens parameters; the same orientation triples (R1 and R2 lists, with signs); u = +1 for all circles.
Coverage: 72,878 lens parameters; no case has bits (no class member has a pair separated by all four others).
In addition, 132 drawable triangle-flip neighbours of qlp members in the identity gauge (transcribed for section 6): 724 cases, no
difference (`compare_nbr.jsonl`).

### 4.2 Chamber data and the symbolic frame (`repo_geom.py`, `geomcheck.py`)

The frame does not depend on the arrangement, so the floating-point data of `qlp.geom` can be checked once for all: at the 120 sample
points that `pcert.cases` draws, the cyclic orders of the rays (as signed triple points) and the sector sign vectors of all 1,800 lines
equal my exact data at the same (rational) points and at my own point g = (1,2,3,5) (constancy). Smallest angle between neighbouring
rays in the float data: 0.0485 rad; |cos| between a float ray and its triple point: 1. The symbolic triple points of `pcert.Frame` and
of `subdiv.SFrame` (3 random integer cones per chamber) equal mine as polynomials: 9,600 vectors, no difference.

### 4.3 Against reality (`reality.py`, `repo_reality.py`)

Drawings: (a) 3,600 random lines of `data/wit_6.txt` (fixed seed; 3,000 of arrangements with at least 24 vertices, 600 with
fewer); (b) 420 drawings of drawable triangle-flip neighbours of class members (175 of them neighbours of qlp members); (c) 400 drawings
of arrangements with a pair of circles separated by all four others (the "bits" branch; 1 to 7 such pairs). For every drawing: the map
of the drawing (rigorous, `geom.py`), an isomorphism onto the code (found for every drawing), the chosen discs and tau; the identity
gauge and one random gauge; both normal forms (H_5 and -H_5). Together 4,420 drawings, 8,840 (drawing, gauge) pairs, 17,680 cases.
Everything is exact: the circles are the binary fractions of the file, the planes, the quadric in frame coordinates, the gaps and the
lens parameters (lam = -Q(P,R)/Q(R,R)) are rationals.

- **Mine:** every one of the 17,680 cases is in my list (with both orientation rules on); every row of my case holds at the drawing:
  1,865,496 rows (1,557,532 + 172,564 + 135,400); the orientation rules hold for the real determinants (208,142 triples); the key of
  the drawing equals the key of its case.
- **Repository:** for every one of the 17,680, `pcert.describe` at the sample point of `pcert.cases` produces the case (exactly one
  matching bit pattern), `chi.passes_exact` does not drop it (R1, R1+R2; not applicable for 904 records of 226 arrangements, C2), and
  every row of the repository's case, evaluated exactly from its own symbolic frame (`pcert.Frame(..).X`) at the drawing, holds:
  1,797,938 rows (1,495,760 + 168,475 + 133,703).
- Coverage of sample (a): 3,581 arrangements with a lens pair, 2,775 with a non-crossing pair, 3,424 with R1 triples, 3,230 with R2
  triples, 99 with a pair separated by all four others; sample (c) adds 400 of the latter.
- **Sensitivity** (`reality_mut.py`, 300 drawings): with one tau flipped the case is not in the list or a row fails 300/300; a lens
  ray with the wrong sign is caught 299/299; an inside triple point declared outside 274/274; one a_t flipped in the orientation rule
  299/299. So the test can see errors of the kinds that matter.

## 5. My checker for the linear certificates (`mycheck.py`, `confirmed.txt`)

Independent of the repository except for one input: the transcribed row descriptors (which inequality is row m of a case), and these
are not trusted: every descriptor a certificate uses must pass my rules, derived from my own enumeration of the case:
a) Q(X,X) < 0 for a triple point inside, b) Q(X,X) > 0 for one outside (by any of its lines), c) Q(P + lam R) < 0 for the lens rays
of the pair (either ray may carry lam; each lam index belongs to one pair and one ray), d) Q(u,u) > 0 for any non-zero combination of
two triple points on the line of a non-crossing pair, e) Q(u,w) < 0 for two future vectors (or two past ones), f) Q(P,R) < 0 for the
two lens rays (or both negated). Then: completeness (every case of my enumeration, at the rule level the file declares, is a case of the
file), the identity in python-flint polynomials over my own frame with g = M g', all c > 0 and at least one term, and the cover (any
longest-edge bisection allowed, including the `vsplit` variant, with a volume test as pruning; the normalised volumes of the leaves
used must add up to 1).

**Result: 66 of 66 confirmed** (`mycheck_all.log`, `confirmed.txt`): 290 cases (exactly my enumeration, no extra case in any file),
3,974 cones, 1,162,894 terms; rows used: b 4,417, f 2,616, a 494, d 438, e 318 (no lens-point row c is used).
Dependence on the orientation rules: all 15 files with `chi` = 1 or 2 need them (without the rules their arrangements have 6 or 10
cases, with them 2; the 9 files with `chi` = 1 need only R1, the 6 with `chi` = 2 need R2 as well, e.g. 228363: 10 cases with R1 alone).
The other 51 are confirmed without any orientation rule.

## 6. Trying to break it

### 6.1 Damaged certificates (`breakit.py`, `run_breakit.sh`, `breakit_summary_final.txt`, `breakit_out/`)

12 files of all kinds (rule level 0, 1 and 2; 1 to 47 cones per case; with and without `vsplit`): 228363, 228370, 207198, 330235,
413324, 450348, 557598, 303613, 557665, 289735, 84520, 185428. Fourteen kinds of damage at a random place (fixed seed) and two controls:

| variant | qverify accepts | my checker accepts | note |
|---|---|---|---|
| coefficient x 3/2, negated, set to 0 | 0/12 each | 0/12 each | identity fails / c <= 0 |
| term deleted, row index changed, monomial changed | 0/12 each | 0/12 each | identity fails |
| cone deleted, cone matrix changed, cones of two cases swapped | 0/12 each | 0/12 each | cover or identity fails |
| case deleted, tau changed, order changed, nlam changed | 0/12 each | 0/12 each | case list differs |
| orientation-rule flag changed (0 <-> 2, 1 -> 2) | 9/12 | 9/12 | accepted exactly when the case list does not depend on the flag (e.g. 450348: 4 cases at every level), so the file is still a complete proof; refused for 228363, 228370, 413324 (10 cases without the rules, 2 with) |
| CONTROL: all coefficients doubled | 12/12 | 12/12 | still a certificate |
| CONTROL: one cone duplicated | 12/12 | 12/12 | still a certificate |

Both checkers agree file by file. The identity failures show that both identity checks are effective.

### 6.2 Certificates offered to drawable neighbours

Triangle flips (`flips.py`, `nbr.py`: every triangular face inverted; all 2,637 flipped maps of the 357 class members are valid
arrangements of the list, found by canonical form): 281 distinct drawable neighbours of qlp members (all in `verified_6.txt`). Each was
offered its member's certificate with the id changed (`altered/nbr/`, deleted afterwards to save space; `breakit.py nbr` makes it again). Refused by both checkers, 281 of 281: `qverify` 210 "case
mismatch", 71 "case count"; mine 152 "a case of the neighbour is not in the file", 128 "rows differ", 1 "a case of the file does
not exist" (`nbr_qverify.err`, `nbr_mycheck.log`).

### 6.3 The linear programs on drawable neighbours

- Exact feasibility, the strongest form: for 420 drawable neighbours of class members (175 of qlp members) every row of the case of
  the drawing holds exactly at the drawing, in two gauges and both normal forms (section 4.3: 1,680 cases, 172,564 + 168,475 rows).
  So no certificate of any kind can exist for these cases.
- The repository's search LP (`pcert.certify`, unchanged; `repo_lpsearch.py`) on 200 of them (175 neighbours of qlp members), at the
  case of the drawing: pointwise at the drawing's own gaps (lam-degree 2): 156 infeasible, 29 "numerical difficulties", 6 time limit,
  **9 "certificate found"**; on the whole chamber (g-degree 4, lam-degree 2, as in the search of the qlp files; 31 runs, 60 s limit):
  23 infeasible, 8 time limit, none found. Positive control: the same pointwise LP finds a certificate for the first case of each of
  the 51 qlp files without orientation rules, 51 of 51.
- **The 9 pointwise "certificates" are floating-point artifacts** (`lp_diag.py`, `lp_diag2.py`, logs `lp_diag_all.log`,
  `lp_diag2_all.log`): all 9 drawings have very uneven gaps (the smallest gap is 8.3e-7 to 7.1e-5 of their sum); the rows the
  LP used are, canonically, exactly the rows of the case; the LP's solution put into the identity with exact triple points at the
  drawing's exact gaps leaves a residual of 1.1e-9 to 2.3e-7 of its largest term: a near-identity of the order of the LP tolerance (1e-7 in
  scaled units), not an identity; and the drawing satisfies every row exactly, so no exact certificate exists. With the case's rows evaluated at the drawing's
  gaps (what `subdiv.prove_case` does when it screens points) 8 of the 9 still report a certificate.
  Consequence: the float LP of the search is not reliable near such points. This does not touch the proof, because the proof accepts only
  exact identities (`exact.check` in qverify, and my checker), and an inexact near-certificate is refused there; but it means that no
  conclusion may ever be drawn from the float LP alone (e.g. from a "PROVED" of `pcert.py`/`subdiv.py` without `EXACT=1`).


## 7. The gaps, and their status

| id | where | kind | status |
|---|---|---|---|
| W1 | 10.1 normal form: the factors that bring H_0..H_4 to normal form may be negative; tau refers to the rescaled forms | wording | stated here |
| W2 | 10.1: every drawing has two normal forms (H_5 or -H_5), so it lies in two cases | wording | stated here; both forms checked on real drawings |
| W3 | 10.1: the sign of X_abc is not fixed in the text (code: h(X_abc) = det[h, H_a, H_b, H_c]) | wording | stated here |
| W4 | 10.1: the rows Q(P + wR) > 0, w in {1/4, 1, 4}, on lines of non-crossing pairs are used by the certificates (438 uses in the qlp files) but not mentioned | fixable | closed: valid by Lemma 10.1(a) (Q positive definite on the line); my checker accepts them only on lines of non-crossing pairs |
| W5 | 10.1: the program drops cases for two more reasons (inconsistent future sign of a triple point; orientation rules) | wording | both justified (section 2.2) |
| W6 | 10.4: "if there is one, there is one in the interior of a cone" needs that the gaps of the drawings of a case form an open set | fixable | closed: move plane 5 alone |
| G1 | Section 16.4 item 4: constancy of the combinatorial data on a chamber, read at one float point | fixable | closed: proof (section 2.2) and exact comparison at the repository's own sample points (section 4.2) |
| G2 | Section 16.4 item 3: the case list is made by one function for search and check | fixable | closed: independent program, identical on 738 (arrangement, gauge) pairs, and both lists contain the cases of real drawings (section 4) |
| S1 | Section 2.2, Krupp proof: the coefficients a_i must be non-zero | wording | one clause (section 2.1) |
| S2 | Lemma 10.2: the proof in the paper is a sketch; the full proof is ORIENTATION_RULES.md | wording | checked, correct |
| C2 | `chi.coherent` can return None (assertion in `chi.cases`) | code robustness | never for the frame classes; refusal, not acceptance |
| L1 | the float LP of the search reports near-certificates for cases that contain a drawing (9 of 200 drawable neighbours) | search tool, not proof | harmless for exact checkers; never trust the float LP alone (section 6.3) |

No fatal gap was found.

## 8. What I proved, what I tested, what I took on trust

Proved (by hand, checked line by line): Lemma 10.1 (a)-(d) and the validity of every row type the code uses; completeness of the case
list for generic drawings (with the two normal forms); chamber constancy; the orientation rules (Lemmas 1-3 of ORIENTATION_RULES.md and
the sign bookkeeping); well-definedness of keys and Lemma 10.3; the cone argument of 10.4 including the boundary remark; the parity
statement behind "the short arc" in `describe`.

Tested (exact arithmetic unless stated; sections 4-6): case lists, rows, orientation verdicts and keys on 738 + 132 (arrangement, gauge) pairs; float chamber data on 1,800 lines; symbolic frame on 9,600 triple-point vectors; 4,420 real drawings (17,680 cases; 1,865,496 of my rows and 1,797,938 of the repository's, all exact and satisfied); a sensitivity test; 20,300 random sphere configurations for Lemma 2; my checker on all 66 files; 12 x 16 damaged files; 281 offered files; the search LP on 200 drawable neighbours with a positive control.

Taken on trust: Section 2.3 (openness, genericity) as a standard fact; that `data/arr_6.txt` and the class list
`data/qlp_nonreal_6.txt` are the objects meant (the codes define the arrangements; the list has 66 entries and a certificate for each);
python-flint's polynomial arithmetic and Python's Fractions; the independent helpers `geom.py` and `tool.cpp` (used only for the
tests with drawings and for finding neighbours, not for the certificates); the transcription of row descriptors is NOT trusted
(validated row by row). Lemma 10.2 is proved by hand only (not in Lean), and 15 of the 66 certificates need it.

## 9. Files, and how to repeat

All in `ROOT/a6-verify/frame_qlp/`. Python: `ROOT/bin/python3.13 -B`. Programs that run the repository's code must be started from
`six-circle-arrangements/src` with `NCW=1/4,1,4 PYTHONPATH=.` (see `run_qverify.sh`).

    W=/tmp/six-circles/a6-verify/frame_qlp; PY=/tmp/six-circles/bin/python3.13
    SRC=/tmp/six-circles/six-circle-arrangements/src      # always give absolute output paths
    # repository case lists (object under test), and comparison with mine
    (cd $SRC; NCW=1/4,1,4 PYTHONPATH=. $PY -B $W/repo_dump.py $W/dump_all.jsonl < $W/jobs_classes.txt)
    cd $W; $PY -B compare.py dump_all.jsonl compare_all.jsonl
    (cd $SRC; NCW=1/4,1,4 PYTHONPATH=. $PY -B $W/repo_geom.py $W/repo_geom.json); $PY -B geomcheck.py repo_geom.json
    # my checker on the 66 certificates
    $PY -B mycheck.py dump_qlp_identity.jsonl > mycheck_all.log
    # real drawings (also nbr_sel_wit.txt and k4_wit.txt -> reality_nbr.jsonl, reality_k4.jsonl)
    $PY -B reality.py sel_wit.txt reality_sel.jsonl 2
    (cd $SRC; NCW=1/4,1,4 PYTHONPATH=. $PY -B $W/repo_reality.py $W/reality_sel.jsonl $W/repo_reality_sel.jsonl)
    $PY -B reality_mut.py sel_wit.txt 300 ; $PY -B orient_mc.py 20000 2
    # break it
    $PY -B breakit.py make breakit_ids.txt ; bash run_breakit.sh
    $PY -B nbr.py nbr_all.txt ; $PY -B breakit.py nbr nbr_qlp_pairs.txt ; bash run_qverify.sh $W/altered/nbr $W/nbr_qlp_ids.txt $W/nbr_qverify
    (cd $SRC; CMAX=30 NCW=1/4,1,4 PYTHONPATH=. $PY -B $W/repo_lpsearch.py $W/lp_todo.jsonl $W/lpsearch_nbr.jsonl)     # LP on neighbours
    (cd $SRC; CASEROWS=1 NCW=1/4,1,4 PYTHONPATH=. $PY -B $W/lp_diag.py $W/lp_suspects_all.jsonl; NCW=1/4,1,4 PYTHONPATH=. $PY -B $W/lp_diag2.py $W/lp_suspects_all.jsonl)

Outputs: `compare_all.jsonl` (per pair: cases, problems = []), `compare_nbr.jsonl`, `repo_geom.json`, `mycheck_all.log`,
`confirmed.txt`, `reality_*.jsonl`, `repo_reality_*.jsonl`, `breakit_summary_final.txt` and `breakit_out/`, `nbr_all.txt`,
`nbr_mycheck.log`, `nbr_qverify.*`, `lpsearch_*.jsonl`, `lp_diag*_all.log`, `qverify_baseline.*`, logs `*.log`.
Stored compressed to save space (gunzip before re-use): `dump_all.jsonl.gz` (transcription of the repository's cases),
`reality_sel.jsonl.gz` (the 14,400 records of sample (a)). Deleted to save space and made again by `breakit.py nbr nbr_qlp_pairs.txt`:
`altered/nbr/` (the 281 offered certificates, 145 MB). The first run of my checker was stopped because its cover search had no pruning
(exponential on `vsplit` files); the pruning (volume of the leaves inside a cone) was added and all 66 were checked again from scratch;
`mycheck_all.log` is that run.
