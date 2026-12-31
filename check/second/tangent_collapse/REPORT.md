# Referee report: the classes "tangent" (65 arrangements) and "collapse" (18 arrangements)

> **Note.** This report was written by an AI agent (Claude) on 29 December 2026 and is kept as it was written; "referee" and "reviewer" mean that agent. It describes the proof as it was on that day: the gaps in the text that it lists are closed
> in the present paper. Names have changed: `a6-verify/...` and `independent-check/` are now `check/second/`, `src/` is `check/first/`, `certs/` is `proofs/`, `data/` is `arrangements/` and `drawings/`. Programs named here that do not exist in this
> repository were used for comparisons and tests on that day and were not kept; the tests that were kept are in `tests/`.

Referee: Claude (adversarial review requested by the author), 29 December 2026. Folder: `a6-verify/tangent_collapse/`.
Everything here was written in this session; no file outside this folder was changed. Repository state read: working tree of
`six-circle-arrangements` as found on 29 December (paper of 28 December, `src/work_qlp/tanverify.py`, `colverify.py`, `prodverify.py`).

## 0. Verdicts

* **tangent (Section 12): complete.** I found no error in Lemma 12.1, in the derivation of the rows, or in the checker. My own exact
  checker, written from the paper and the file format and sharing no code with the repository, confirms all 65 certificates.
  Gaps of exposition only (W1–W4 below); none affects the 65 files.
* **collapse (Section 13): gaps that can be closed; I closed them.** The written proof leaves out three things that the argument needs:
  (G1) why Lemma 4.1 (one simple first event) applies to steps 2 and 3, which start from degenerate configurations;
  (G2) the derivation of the list of possible first events of step 3 — the paper names kinds of events, the checker computes a list, but
  nowhere is it shown that the list is complete; (G3) in Lemma 13.1, why the outcome of the motion is locally constant (transversality of
  the events) and why "every term" may be required at once. I give the missing arguments in Section 3 below. They are short and I am
  confident in them. All 18 certificates are confirmed by my own checker; the polynomial identities in that checker are tested at random
  points modulo two random 61-bit primes (probabilistic: a false identity would pass with probability below 10^-23 over all 991
  identities), everything else (validity of every term, coverage of the chamber, equations, the combinatorics of pairs and events, the key
  logic) is exact.

No counterexample, no false certificate, no violated inequality was found.

## 1. What I read

Paper: Sections 2, 4 (the motions and Lemma 4.1, needed for Section 13), 10, 11 (the terms used by the collapse runs), 12 and 13
(`paper/s2.tex`, `s4.tex`, `s6.tex` complete), Section 16 (`s7.tex` from line 97). Code, line by line: `src/work_qlp/tanverify.py`
(602 lines), `src/work_qlp/colverify.py` (207 lines), the parts of `prodverify.py` that `colverify.py` calls (`Terms`, `verify_part`,
`boxes_refute`, `tree_refute`, `flip_refute`, `box_identity`, `_box_terms_mono`, `_pbox_fast`, `covered`, `case_key`, `valid_rows`,
`arc_rows`), `chi.py`, `pcert.py` (`Frame`, `describe`, `cases`), `qlp.py` (`tdata`, `geom`), `hyp_lp.blocks`, `src/angdump.cpp`;
the notes `src/explore/fresh/collapse/NOTES.md`, `src/explore/fresh/tangent/NOTES.md`, `src/work_qlp/ORIENTATION_RULES.md`; the
referee notes of Section 10 (`a6-verify/frame_qlp/FRAME_NOTES.md`), which appeared during my work and which I use in Section 8.

## 2. Section 12 (tangent lengths): referee notes

**Lemma 12.1.** I checked (a)–(f) line by line; all proofs are correct.
(a) Q restricted to the line of a crossing pair has signature (1,1), so Q(X,Y)^2 > Q(X,X)Q(Y,Y) for independent X, Y; for two outside
points Q(X,Y) > 0 excludes a zero on the segment, Q(X,Y) < 0 (hence < -t_X t_Y) gives one at u = t_Y, v = t_X; the reversed triangle
inequality follows. (b) positive definite line: Cauchy–Schwarz and the strict triangle inequality for independent vectors. (c) reversed
Cauchy–Schwarz. (d) the segment argument (Q concave on m y + r b, positive at both ends) and the signature (1,1) of span(y, b); x is no
multiple of y; transitivity by convexity of the future cone; -y = (1/m)(-x) + (1/m) b. (e) the displayed identity. (f) the projection
formula Q(pi u, pi w) = Q(u,w) - Q(u,X)Q(X,w)/T_X; the image of the future cone is convex, misses 0 and lies in Q < 0, so in one nappe;
s Y = +-m X + z gives pi(sY) = pi(z). Strictness of every strict row at every drawing of a case: two different triple points are
independent because no 4x4 minor vanishes in an open chamber; a triple point is not on the sphere at a drawing (generic).

**Rows that the 65 files use.** Only the kinds s, l, c, n, o, p (products of t, d, r), P, C, F and T2 occur (counted in all 65 files:
r 226,822, p 222,299, t 111,423, d 106,353, c 6,324, T2 2,839, l 2,785, n 1,964, s 1,244, o 647, P 95, F 61, C 14). 219 cases have one
identity, 6 cases a tree of cones (26 splits, 18 of them at a ratio). No file uses boxes, quotient rows D, the cubic rows M, or Q2, C2,
A2, V, N, i. Each used kind follows from Lemma 12.1 as stated in the checker's docstring; I re-derived all of them (Section 5).

**W1 (wording; not in the paper, used by the checker).** The sign of Q(X,Y) for two triple points on the line of a crossing pair (rows
l, c, r) is derived by the checker from "every position of the two zeros of Q on the line that agrees with the case". The paper does not
state or prove this rule. It is correct; a short proof that uses the case directly: let n1, n2 be the future null vectors of the two
vertices, so Q(n1,n2) < 0 and Q(an1 + bn2, cn1 + dn2) = (ad + bc) Q(n1,n2). The null lines cut the plane into four quadrants (signs of a,
b). Two vectors in one quadrant have Q(u,w) of the sign of Q(u,u), two vectors in opposite quadrants the other sign; in adjacent
quadrants nothing is known. The case fixes the sectors of the 8 signed rays in which n1 and n2 lie (Lemma 10.1 b), hence the quadrant
of every signed triple point. My checker uses exactly this; the repository's rule gives a subset of these signs (in 1,000 cases of real
drawings never a different one and never one that mine lacks, and always the true sign).

**W2 (wording / checker scope).** `tanverify.py` accepts many more row kinds than Lemma 12.1 covers or the files use: the rows A2
(signature (2,1) of Q on a hyperplane through an inside point — a different argument, given only in the docstring), the quotient rows D
on boxes, the cubic rows M and C2, the weak rows Q2, V, and the rows N, i. They are argued in the docstring and are not needed for the
theorem. I tested several of them at real drawings (V, M, P, Q2 forms, A2 forms, N, i; Section 6): no violation. Recommendation: either
add them to Section 12 or restrict the checker to the kinds the files use (a smaller surface).

**W3 (wording).** Every listed case is also checked in its mirror form (gaps reversed, plane 5 and tau_5 negated, rows of plane-5 points
with changed signs); a key counts as refuted only when all its cases, mirrors included, pass. This is sound (the mirror is verified with
its own rows) but is not described in the paper.

**W4 (minor).** Lemma 12.1(a) should say "X ≠ Y" (independent); (d) needs Q(x,x), Q(y,y) > 0, which the lemma says in its first words.

**Example 12.2** (not used by the theorem). I checked its algebra with sympy (`tools/example12.py`): all triple points lie on their
planes, p X_045 = c X_145 − S X_245, cA = X_245 + p E', c X_234 = q X_245 − T E', the two bounds for t_125^2 and c^2 t_124^2, and the
minors (s, q+1, qs − 1, ... — so the key is "s, p, q > 0, qs < 1"); the final contradiction is T − c = p > 0. I did not re-derive the
facts (i)–(vi) from the arrangements (the repository's check4.py does).

## 3. Section 13 (limit positions): referee notes

The argument is: shrink c (step 1) until a triangle face T1 on side s collapses to P1; continue in the parabolic pencil at P1 (step 2)
until a second triangle T2 collapses to P2 ≠ P1; turn c about P1, P2 (step 3) until the next event; the limit satisfies two or three
linear equations for Q and the closed inequalities of a case (Lemma 13.1), and a product certificate modulo the equations, with a strict
term that does not vanish on the solution space, excludes it. I checked every step. Steps 1 and 2 and Lemma 13.1 are correct as far as
they are written; three things are missing.

**G1 (gap, closed): Lemma 4.1 in steps 2 and 3.** Lemma 4.1 gives one simple first event for a drawing chosen generically in a manifold M
on which the motion acts. Steps 2 and 3 start from the end of the previous step, a degenerate configuration, and the paper does not say
why that start is generic in the relevant M. Repair: let M1 be the configurations in which c passes through the crossing of two given
circles a, b (a smooth hypersurface: the crossing depends analytically on a, b, and the condition has nonzero derivative in c). Every
configuration y of M1 near the end of step 1 is itself the end of step 1 of a drawing: take O generic in the disc of y on side s and run
the pencil of y and O back for a short time (the event at P1 is a simple flip). So the ends of step 1 fill an open subset of M1, they can
be taken outside any countable union of proper analytic subsets of M1, and Lemma 4.1 applies to the parabolic flow on M1 (analytic local
diffeomorphisms of M1). The same with M2 = {c passes through the crossing of a, b and the crossing of a', b'} for step 3, where the motion
is the rotation in the pencil through the two points. The collapse NOTES.md contains this idea ("the motion itself can be varied"); the
paper should state it.

**G2 (gap, closed): the list of events of step 3 is not derived.** The paper lists kinds ("a third triangle shrinks; c becomes tangent to a
circle through P1 or P2 at this point; or another event (a digon collapses, two of the points come together, and so on)"); the checker
computes, per direction, a list that is often a single event: in 16 of the 18 files every pair is handled through a direction with exactly
one possible event (all except 84927 and 320488, which use a certificate for the pair alone; `out/col_structure.txt`). Everything rests on
the completeness of that list, which is nowhere argued. The
argument: after step 2 the arrangement is T with the closed triangles T1, T2 contracted to P1, P2, and nothing else changed. In the pencil
through P1, P2 every other point is swept once per half turn; the arc A (after the base of T1) moves into one side and B into the other.
With all other circles fixed, the configuration degenerates in codimension one only when (i) c passes through a crossing w ∉ {P1, P2} of
two other circles, (ii) c becomes tangent to a circle y — at P1 (or P2) if y passes through it, elsewhere otherwise, or (iii) c = y for a
circle y through P1 and P2. (A crossing of c with x cannot reach P1 unless x passes through P1.) For generic data the first one is single
and transversal (see G3). In (i) the three circles bound, just before, a small triangle near w that no other circle meets; it is a face of
the contracted arrangement without the vertices P1, P2, hence a triangle face of T with no vertex of T1, T2, with its edge on the moving
arc and on the side into which that edge moves ("tri"). In (ii) at P1: c and y meet at P1 and at a second point Z; the region between
them that shrinks to P1 is bounded by the edge of c from P1 to Z and an edge of y; if another circle met it, a crossing on the edge of y
(fixed) or a tangency or a whole circle inside would be met first; so it is a digon face with the vertex P1 of the contracted arrangement
("tan T1 y"). In (ii) elsewhere: a small digon face of T with an edge on the moving arc and no vertex of T1, T2 ("dig"), or a circle that
misses c on the side into which the arc moves ("out"). In (iii) no crossing of two other circles may lie in the region swept until c = y,
which is the union of the two lunes (side s of c, side of y containing the arc that moves into s) and the opposite one ("eq"). A face with
the vertex P1 or P2 can never shrink to a point, since P1 and P2 are fixed and the edges of c, a, b meet there at nonzero angles. The
checker's list (colverify.events) contains this list (in 101,654 directions of 3,000 random arrangements and all 372 directions of the 18:
always a superset; it adds "tri" for triangles with a vertex of T1 or T2 off the moving edge and "eq" when it cannot read the side of y);
more events only make the rule weaker. My own derivation (colevents.py) is this list. Simulations on true drawings (Section 6) found every
actual first event in both lists.

**G3 (gap, closed): Lemma 13.1, local constancy and "every term".** The proof says that the map from the five circles to V is analytic and
locally injective, "so its image contains an open part of V". This needs that the set of data whose motion ends with the given (T1, T2, e)
(and a given case) has nonempty interior. That holds because every first event is transversal for generic data: in step 1 the condition
for a crossing w is linear in the pencil parameter, <c - t o, w> = 0, with nonzero slope; in step 2 likewise; in step 3 the conditions are
a cos θ + b sin θ = 0 (simple zeros unless a = b = 0) and the tangency conditions, whose double roots form a proper analytic subset —
except for circles through P1 or P2, where the tangency is always a double root of <c(θ), y>^2 = 1 but is detected as the zero of the angle
at that point, which turns monotonically. So times and positions of the events depend analytically on the data, the combinatorial outcome
is locally constant near generic data, the image is open by invariance of domain, and a case occurs on a set with interior (finitely many
cases, Baire). "Every term that does not vanish identically on V is > 0": for a certificate only finitely many terms matter; for all terms
at once one needs a countable intersection of dense open sets (Baire again). Both are routine; they should be said.

**Smaller remarks.**
* The paragraph after Lemma 13.1 ("an event without a certificate leads to rejection") does not describe the checker: an event without a
  certificate of its own is accepted when a certificate for (T1, T2) alone refutes the key. That is sound (the positions just before the
  event have the key of the event when the limit lies in an open chamber, and some key otherwise), and Lemma 13.1's last sentence covers it.
* Twin triangles (two triangle faces on side s with one apex and a common base vertex; in 291674, 293449, 308257, 311905, 320488 they
  give two pairs with the same circles): which of the two collapses depends on the drawing; both pairs are in the list, and the runs are
  keyed by circles, so both are treated, each with its own events. (My first simulation got this wrong, the checker does not.)
* Pairs with equal circles (the two crossings of a, b as apexes) and coaxal third events: the equations are dependent or the limit has
  no key; no certificate is accepted for them. None of the 18 files needs them.
* The tangency equation Q(X_T, X_cyz) = 0 for one z with p[z] ≠ 5 is equivalent to "the line of c and y is tangent at X_T" for every
  admissible z (the line is spanned by X_T and X_cyz). Correct.

## 4. The two checkers, line by line

**Facts taken from the arrangement.** Both checkers read the arrangement through `hyp_lp.blocks` → `./angdump4` (source `src/angdump.cpp`):
for every curve the vertices in cyclic order with the disc on the left (`C`), the two curves of every vertex (`X`), and for every vertex and
curve not through it the side, 1 = inside the "disc" = the side that does not contain face 0 (`S`). My own parser of the codes
(`tools/arr.py`, dart-based, from the code format of the paper's appendix) produces the same C, X, S for all 83 arrangements and 612 others.
`tanverify` derives from them the crossing pairs and the vertex side vectors (`qlp.tdata`), the orientation triples (`chi.triples`), the
cases with their rows (`pcert.describe`). `colverify` derives the faces (`Arr`: union-find on flags), the triangles at c, the pairs and
the events.

**tanverify.py.** Checked: every case of the file is a case of the enumeration of its gauge; each row is rebuilt from the case (sides from
the rows s, signs on crossing lines by `line()`, the order by `front()` with the transitive closure, the future lifts, the 4x4 minors with
one-signed coefficients, the relation of three points on a line as a polynomial identity, the conditions of the triangle rows); the cones
of a tree are built from the splits; the multipliers are recomputed and the identity tested in integers (`holds`); every listed case and
its mirror; a key is refuted in a gauge if all its cases are; Lemma 10.3 over the parts. I found no error. Observations: (a) the signs that
`line()` and `front()` read at the point (3, 5, 7, 11) are constant on the chamber: I checked that all 10,800 brackets of points on lines
(120 chambers × 15 lines × 6 pairs, in both coordinate choices) and all 15 minors have one-signed coefficients; (b) the accepted kinds go
far beyond what the files use (W2); (c) `multipliers()` only finds a kernel vector when the kernel has dimension one; harmless (a refusal).

**colverify.py.** Checked: the header and the admissibility of (c, s) (`side_ok`), the triangle faces at c (`triangles`), the pairs with
different apexes (`pairs`), the events of both directions (`events`, superset of the true list, see G2); every run: triangles with c,
the event of a kind that can be certified ('tri' with a third triple, 'tan' with T ∈ {T1, T2} and y ∈ T), the gauge with all circles of
the equations in planes 0..4, the equations (Q(X_T,X_T) for collapsed triangles, Q(X_T, X_cyz) for a tangency), their independence, the
projection P (P P = m P, L P = 0, trace = m · dim — together image P = solutions), the terms of `prodverify` re-derived and substituted
q = P r, refusal of a strict term that vanishes after the substitution, the box/cone machinery of `prodverify` unchanged; the key logic
of Section 13 (keys of the first gauge minus those refuted by ordinary parts; for every pair a direction with every event refuted for every
remaining key by a run of the event or of the pair alone). I found no error. Observations: (a) a divisor term H inside a run is projected
twice (PTerms.get calls Terms.get, which calls the overridden get for the inner term); since P^2 = m P this multiplies the term by m^2 > 0,
so it is harmless, and no file has H terms; (b) cubic terms are refused in runs; (c) the original checker loads the whole file as one
Python object (memory about 0.1 GB + 13.5 times the JSON text); for the four largest certificates (252–433 MB of JSON) that exceeds the
3 GB I was allowed, so I ran it on the other 14 (Section 6).

## 5. My programs (folder `tools/`; no repository code is imported unless a file says "comparison")

| file | what it does |
|---|---|
| `arr.py` | parser of the codes of `data/arr_6.txt` (darts, curves, faces, sides, C, X, S); compared with `angdump4` (comparison only) |
| `frame.py` | the frame of Section 10: planes, triple points (cofactor convention of the files), the 15 minors (checked one-signed) |
| `cases.py` | my enumeration of the cases (Lemma 10.1), the orientation rule of Lemma 10.2 (R1 and R2), keys (Section 10.3) |
| `linalg.py` | a positive kernel vector by exact linear algebra (python-flint), verified exactly in integers |
| `tanchk.py` | **my tangent checker**: rows s, l, c, n, o, p(t, d, r), P, C, F, T2 derived from my cases, cone trees, mirror cases, keys |
| `colevents.py` | the combinatorics of Section 13 (admissible sides, triangles, pairs, events of step 3), dart-based faces |
| `jstream.py` | lazy reading of the large JSON files (one chart at a time; needed for the 3 GB limit) |
| `colchk.py` | **my collapse checker**: terms L, D, N, A, S from my cases, equations and V0, charts, box tilings, flip/split trees, cones, randomized identity test, key and pair logic |
| `drawing.py`, `realframe.py` | a stored drawing matched to its code by a map isomorphism; the drawing in the frame of a gauge (exact) |
| `tanreal.py` | rows at true drawings (both checkers, all kinds, polynomial and semantic values) |
| `colsim.py` | the three steps of Section 13 on true drawings; events against both lists; terms at the limits |
| `tansearch.py` | an LP search for tangent certificates on the cases of true drawings |
| `break_tan.py`, `break_col.py`, `neighbours.py`, `run_offers2.sh` (`run_offers.sh`: first version, mislabelled "NOT CONFIRMED" as accepted; its outputs were reclassified from the raw column by `reclassify.py`), `run_break_rest.sh` (stopped by me during the generation of the collapse offers; its second half is `run_rest2.sh`), `run_rest3.sh`, `memguard.sh`, `nbr_truekey.py` | damaged certificates and certificates offered for drawable neighbours; the key of the true drawing of a neighbour |
| `cmp_cases.py`, `cmp_events.py`, `brackets.py`, `keysets.py`, `example12.py`, `exact_flagged.py`, `col_structure.py` | comparisons and small checks |

## 6. How my checkers work, and what they confirm

**Common part.** The arrangement is read from `data/arr_6.txt` with my parser (same C, X, S as the repository's `angdump4` on 695
arrangements). Cases (`cases.py`): for every chamber order (120), every tau with tau_0 = 1 and every choice of the inside arc for pairs
separated by all four other circles, the 8 signed rays of every line in counterclockwise order at the exact point g = (2, 3, 5, 7), the
sector of each vertex from its side vector, the rows of Lemma 10.1 (b)–(d), the orientation rule (R1 and R2 of ORIENTATION_RULES.md), the
key. All decisions are signs of 4x4 minors or of brackets, which are one-signed polynomials in the chamber (checked for all 15 minors and all
10,800 brackets). Compared with the repository on all 172 (arrangement, gauge) pairs used by the 83 certificates: the same 1,136 cases,
with the same linear rows, future signs, arc rows (up to the order of the two boundary rays, which is geometrically irrelevant: it exchanges
A_1 and A_2) and keys. Certificate entries are matched to my cases without using the repository's "bits": an entry refutes a case of mine
with the same order and tau only if every one of its rows/terms is valid for that case and its identity holds.

**tanchk.py** derives every row of the kinds used by the files from my case (Section 2 and W1; the order "in front of" by the start rule
12.1(e) from the inner points of my case and its transitive closure; the triangle rows d, r with the relation of three points verified as a
polynomial identity), pulls the rows back to the cones of a tree, builds the linear system, finds a positive kernel vector by exact rational
linear algebra and checks it in integers. Mirror entries are used for the mirror cases. Keys: Lemma 10.3 over the parts. Like the
repository's checkers, mine counts a key of the first part that does not occur in another part as refuted there (`keys.get(k, True)`);
this is sound because the key (signs of the 15 minors of the six circles, with tau) does not depend on the gauge and a key without a case
in a complete enumeration has no realization. It never matters here: for all 83 files the sets of keys of all gauges used are equal
(`tools/keysets.py`, `out/keysets.txt`), and at true drawings the key was the same in every gauge and both representations
(`out/nbr_tan_truekey.txt`).
**Result: 65 of 65 confirmed** (`out/tanchk_all.txt`, log `out/tanchk_all.log`): 225 keys, every one refuted in some gauge; 450 cases
of my enumeration refuted by an entry of the file (directly or as a mirror); the other 287 cases have no entry in their gauge (their keys are
refuted in another gauge, or the gauge only serves to list the keys); no case that has an entry failed;
4,025 s in all on one core. Every multiplier vector was found by exact rational linear algebra and verified in integers.

**colchk.py** reads the files lazily (largest 433 MB of JSON; peak 1.6 GB), checks (c, s), pairs and events with `colevents.py`, the runs
(triangles, event kind, gauge, equations, an exact basis of V0 = the solutions, dimension 10 − #equations), every term of every box against
my case (L: two rows of the case; D: two points on a crossing line or two inside points; N: two points on a non-crossing line; A: an arc
row; S: a nonzero integer vector), that every strict term is not identically zero on V0 (exactly, symbolically), the 14 charts cover the
chamber, the boxes tile the cubes, the flip/split/cut trees, the cones (bisection tree), the multipliers positive. The identity of a box is a
polynomial in the box coordinates y and the coordinates r of V0 (after division of each term by its largest monomial in the chart
coordinates, as in the file format; the contents are computed here symbolically). It is evaluated at 2 random points modulo each of two
random primes of 61 bits (drawn with `random.SystemRandom` for every run). If the identity is false, a nonzero coefficient of its
numerator, an integer of B bits, has at most B/60 prime factors of that size, out of about 2.7·10^16 such primes; even for B = 10^5 (far
more than the coefficients here) a random prime kills it with probability below 10^-13, and modulo any other prime a random point is a zero
with probability below 70/2^60 < 10^-16. So a false identity passes both primes with probability below 10^-26 per box, below 10^-23 for
all 991 boxes together. This is the only probabilistic step; everything else is exact. (Any positive monomial divisors would give a valid proof, so
an error in my content computation could only make a true identity fail, not a false one pass.) Then the logic of Section 13.
**Result: 18 of 18 confirmed** (`out/colchk_all.txt`, log `out/colchk_all.log`; a first run with two fixed primes gave the same,
`out/colchk_all_fixedprimes.txt`): 991 identities (boxes and cones), 21,650,352 entries, every term valid for its case, every chart
cover and box tiling correct, every run's equations independent; for every pair (T1, T2) a direction whose events are all refuted for all
remaining keys. 316 s, peak memory 1.6 GB. The structure of each proof (pairs, my events of both directions, runs) is in
`out/col_structure.txt`; in 16 of the 18 every pair is covered through a direction with a single possible event.

**Control runs of the repository's checkers** (this working tree, this machine). `tanverify.py` on the 65 original files: **65 accepted**
(`out/tanverify_originals.txt`, `.log`; 486 s, 1.2 GB). `colverify.py` on the 14 original files that fit, one at a time under a memory limit
of 2.8 GB (the 13 smaller ones and, alone on the machine, 84927): **14 accepted** (`out/colverify_originals.txt`, `.log` with time and
memory per file: 38–198 s, 0.44–2.40 GB). The other four (108585, 233438, 320488, 84116) would need about 3.5, 3.6, 4.4 and 5.9 GB (memory
≈ 0.1 GB + 13.5 × the JSON text, which fits all 14 measurements within 12 %; even 12 % less would exceed 3 GB), more than I was
allowed. With CERTDIR pointing to an unmodified copy of 431895, `colverify.py` accepts it (`out/control_colverify_certdir.txt`; 40 s, 460 MB): the damaged and the offered files of
Section 8 were read through the same mechanism, so their refusals are not an artefact of the set-up (for tangent the same is shown by the
two damaged copies that both checkers accepted).

## 7. Tests against reality

**Drawings.** Lines of `data/wit_6.txt` (floats, read as exact binary rationals); the crossing sequences by the rigorous ball arithmetic of
`independent-check/geom.py`; my own map from the sequences; an isomorphism of maps (reflections allowed) onto the map of the code gives the
labels and, comparing sides at all vertices, the sign sigma_k between the disc of the code and the planar disc (always consistent). In the
frame of a gauge (`realframe.py`) planes, gaps, Q and tau are exact rationals; tau is checked against the code's sides at every vertex.

**Tangent (`tanreal.py`).** For each drawing a random gauge, and both representations of plane 5 (the case and its mirror).
Two runs (`out/tanreal_run1_seed2027.txt`: `tanreal.py 2400 2027`, stopped by me after 525 lines when the faster version was ready;
`out/tanreal_run2_seed3031.txt`: `tanreal.py 1750 3031`): **2,175 drawings, 4,350 cases**, at least 2,171 distinct arrangements (4 lines
of `wit_6.txt`, one drawing per arrangement, were drawn by both runs, with different random gauges) (100 further drawings were
skipped because their arrangement has no coherent orientation, so that the repository's case list is undefined for it and no certificate
can pass). For every one the case of the drawing was found in my enumeration and in the repository's (exactly one each) and the drawing
satisfies the orientation rule. Every candidate row of the finite kinds was offered to both checkers: s, l, c, n, o, C (all pairs and
signs), the linear t-inequalities t, d, r (all lines and ordered triples), F (all X, U, V and signs), and for the repository also N and i.
**The two checkers accepted exactly the same rows of every common kind** (s 87,000; l 266,966; c 255,562; n 81,600; o 385,914;
C 625,224; t/d/r 307,262; F 15,160,236), the repository in addition N 40,800 and i 26,880. **Every accepted row is positive at the
drawing**: 1,324 values were below the 40-digit tolerance (near-degenerate drawings: C 74, F 1,248, N 2) and were recomputed in exact
rational arithmetic: all positive (run 1: the file lists them as "ROW VIOLATED" by the float test, 22 C and 252 F;
`tools/exact_flagged.py` recomputes them exactly, `out/exact_flagged_run1.txt`: "274 rows recomputed exactly, 0 not positive";
run 2 does the exact recomputation itself and counts them as "small but exactly positive"). Products: 230,721 rows p, 174,000
rows P, 87,000 rows M (repository only), all positive; weak forms: 80,120 rows V, 70,050 forms Q2, 292,250 forms A2, all ≥ 0. The polynomial
that each checker builds was evaluated for all rows of the kinds s, l, c, n, o, i, C, N, t, d, r and a 2 % sample of the others
(2,011,596 of mine, 2,079,276 of the repository's): every value equals the value from the definition. All 342,368 signs on crossing lines
that my rule derives are the true signs, and every sign the repository derives is among them; all 771,828 relations of the order "in front
of" (mine and the repository's) hold (Q(x, y) > t_x t_y at the drawing).

**Collapse (`colsim.py`).** For every admissible (c, s) of the drawing: step 1 with a random point O on side s (the first event is the
smallest positive root among all crossings of two other circles and all tangencies), step 2 in the parabolic pencil at P1, step 3 in both
directions in the pencil through P1, P2; tangencies with circles through P1 or P2 are found as the zero of the angle (a double root of
<c, y>^2 = 1), c = y for circles through both. Which twin triangle collapsed is decided from the remaining crossings; which direction moves
the arc A into side s from a crossing on A identified by its side vector. Then at the end of every 'tri' or 'tan' event and at a random
position between step 2 and the event, the configuration is written in a gauge with the circles of the equations in planes 0..4 (plane 5
a random free circle), the case of the arrangement with this order and tau whose rows hold is found, and every term L (all products of two
rows), D, N, A of that case is evaluated with each Q(X, Y) normalised by |X| |Y| max|Q_ij| (50 digits), and for the terms that are 0 it is
tested whether they vanish identically on V0 (random evaluation of the projected polynomial). 

Two runs: the 1,288 drawable arrangements within ±40 of the 18 collapse arrangements in the list (`out/colsim_neighbours_v2.txt`;
similar codes, similar maps) and 600 random drawings (`out/colsim_random600.txt`). Together **1,888 drawings of 1,887 distinct drawable arrangements**, 1,857 with an admissible
side, **7,730 runs** (c, s). In every run the first events of steps 1 and 2 were triangle collapses of triangles of my list forming a pair
of my list (0 exceptions). Step 3 in both directions: **15,384 first events** (tri 9,321, tan 3,343, dig 1,957, out 488, eq 275); **every one
was in my list and in the repository's list for its direction** (0 exceptions). In 38 runs (0.5 %) the program could not tell which direction
moves the arc A into side s (no crossing on the arcs could be identified, also not by the cyclic order of the crossings, a fallback added for
the second version of the first run: `out/colsim-v1-neighbours-without-fallback.txt` is the first version, with 21 instead of 6 such runs and
otherwise the same results); those directions were not compared. Limit positions: **8,527**
ends of 'tri'/'tan' events and **12,513** positions between step 2 and the event (3,634 + 654 others were skipped because the equations need
all six circles or because the pair has equal circles or the event is coaxal: no certificate is accepted there). For all of them a case of
my enumeration with all rows ≥ 0 was found; **14,761,914 terms** evaluated: none negative; every term that is 0 at the position vanishes
identically on V0 (1,572,303 of them); every term that does not vanish on V0 is > 0 (smallest normalised values: 3 positions below 10^-25,
none below 10^-35 at 50 digits); the normalised minors stay away from 0 (smallest above 10^-6 except at 83 positions, none below 10^-25).
So the claims of Section 13 — the list of events, "the limit lies in an open chamber", "all rows and terms are ≥ 0", "the terms that do
not vanish on V are > 0" — hold in all these cases.

## 8. Attempts to break it

**Damaged tangent certificates** (`tools/break_tan.py`, outputs `out/break_tan_mine_fixed.txt`, `out/break_tan_repo.txt`). 156 copies of 21
files (all small ones and two each of the two largest), each with one random change: the sign of an l or c row (22), a triple point of a
row (2), a column removed (22), an exponent of a monomial +1 (15), tau of a case changed (12), a case removed (20), two circles of the
gauge exchanged (13), a factor d turned into r or back (20), the chamber order changed (12), two rows exchanged with their monomial lists
kept (18). Both my checker and the repository's refused 154; both accepted the same two, which were exchanges of two rows with identical
monomial lists — the same certificate (checked: identical multiset of columns).

**Damaged collapse certificates** (`tools/break_col.py`; `out/break_col_mine.txt`, `out/break_col_repo.txt`). For 431895, 309462, 430372
(with a flip tree) and 308257 (two runs) one copy for each of 14 kinds of change: a coefficient doubled, an entry removed, the sign of a
row in an L term, the points of a D or N term, a Bernstein index, the side s, the circle c, the event of a run, the gauge of a run, a case
removed, a run removed, a box removed or added, the tree of a chart, a triangle of a run. **My checker refused all 56; the repository's
checker refused all 28 copies of 431895 and 309462** (I ran it only on the two small files, for time), with the expected reasons (identity
fails; term not a product of rows of the case; D term not valid; a term vanishes on the solutions; bad triangles or event; boxes do not tile;
case not in the enumeration; pair not refuted; a digon at c on this side). The doubled coefficient and the removed entry were caught by my
random evaluation in every case, as they must be.

**Certificates offered for drawable neighbours** (`tools/neighbours.py`; `out/nbr_tan_*.txt`, `out/nbr_col_*.txt`). For every class
member i the certificate of i was offered, with its id changed, for the nearest drawable arrangement on each side of i in the list
(drawable according to the independent check, `independent-check/results/my_drawn.txt`; neighbours in the list have similar codes).
*Tangent*, 130 offers: **both checkers refused all 130.** The repository's reasons: the sign of Q(X, Y) in a row does not follow
from the neighbour's case (65; 11 of them on a crossing line), a case not in the enumeration (28), no common line of a non-crossing pair (23), a key not refuted (7), wrong kind of line (3), no positive
solution (3), reversed triangle inequality without its condition (1). Mine: in 122 offers no entry fits any case of the neighbour; in 8
offers entries refute some keys of the neighbour (14 of 640 keys), legitimately, where a case of the neighbour coincides with a case of the
original. For the 5 of these 8 neighbours that have a drawing in `wit_6.txt` I computed the key of the true drawing in every gauge of the
file and in both representations (always one and the same key): it is always among the keys left open (`tools/nbr_truekey.py`,
`out/nbr_tan_truekey.txt`). *Collapse*, 36 offers: **my checker refused all 36** (35 times a pair (T1, T2) of the neighbour is not
refuted because the neighbour's events differ, once the side is not admissible); **the repository's checker refused all 26 offers made
from the 13 smaller files** (a term is not a product of two rows of the neighbour's case 15, an N term not valid 5, a certified case not a
case of this gauge 4, an A term not valid 1, a pair not refuted 1; `out/nbr_col_repo.txt`, `tools/run_rest3.sh`). These refusals are
mostly combinatorial (the neighbour's faces, events or cases differ); the deeper attacks on the identities are the damaged files above.

**Certificate search on drawable cases** (`tools/tansearch.py`, `out/tansearch_230.txt`). For 220 drawable arrangements (true drawings,
random gauge; 10 more skipped for lack of a coherent orientation) the case of the drawing was given to a linear program over all accepted
rows of the kinds s, l, c, n, o, C, 1,500 random products p, 300 products P and 500 rows F of my checker, with monomial multipliers to a
common degree 2 in the gaps (4,270–8,371 columns, 1,652–3,167 equations): A m = 0, m ≥ 0, sum of the multipliers 1. Result: 217
infeasible, 2 stopped at the time limit of 120 s, 1 numerical failure; no program found a solution, so there was nothing to verify. This is
a much weaker search than the repository's (no trees, low degree); it is a sanity check of the row polynomials as a whole, not a proof.
For collapse I ran no certificate search (the repository's prover is far too heavy for the limits here). The limit test of Section 7 takes
its place for the runs that real drawings produce: at 8,527 real end positions and 12,513 positions before the event every term is ≥ 0
and every term that does not vanish on V0 is > 0, so for these (drawing, run) pairs no certificate of the accepted form (a combination with
positive multipliers that vanishes on V0 and contains a strict term) can exist. This is a check of the soundness claims, not a search.

## 9. What I took on trust, and what I did not do

* Section 10 beyond my own enumeration: that every drawing lies in an enumerated case (Lemma 10.1 and the orientation rule). My enumeration
  is an independent implementation of the same rules and agrees with the repository's on every gauge that the 83 certificates use; the
  completeness of the rules themselves is proved by the referee of Section 10 (`frame_qlp/FRAME_NOTES.md`, items 1–6), and in my tests
  the case of every true drawing (2 representations × all tested drawings) was in both enumerations and satisfied the orientation rule.
* Lemma 4.1 and Section 4 (first events) as written, with my repair G1 for steps 2 and 3.
* Python 3.13, python-flint 0.9 (nmod_mat.rref, fmpz_mat.solve: only to find candidate multipliers, which are then verified exactly in
  Python integers), sympy (primality of the random primes), mpmath (the reality tests only).
* For collapse: my checker verifies the identities by random evaluation (probabilistic, Section 6), not exactly. The repository's exact
  checker `colverify.py` accepted the 14 files that fit in 3 GB when I ran it (Section 6); for the four largest (108585, 233438, 320488,
  84116) the only exact check is the original session's, which I did not repeat.
* `independent-check/geom.py` (crossing sequences of a drawing; rigorous ball arithmetic) — used as allowed.
* I did not run the repository's certificate search programs (tprove.py, cartpool.py, colrun.sh); `tansearch.py` is my own, smaller
  search (Section 8).

## 10. Files of this folder

* `REVIEW.md` this report; `confirmed.txt` the 83 indices my checkers confirm (class and source of the verdict).
* `tools/` my programs (Section 5).
* `out/tanchk_all.txt`, `.log` my tangent checker on the 65; `out/colchk_all.txt`, `.log`, `.time` my collapse checker on the 18 (random
  primes), `out/colchk_all_fixedprimes.*` an earlier run with two fixed primes.
* `out/cmp_cases_certs.out` my case enumeration against the repository's on the 172 gauges of the certificates;
  `out/cmp_events_rand3000.txt` my events against colverify's on 3,000 random arrangements; `out/col_structure.txt` pairs, events and runs
  of the 18 collapse files.
* `out/tanreal_run*.txt` the rows at true drawings, `out/exact_flagged_run1.txt` the exact recomputation of the small rows of run 1
  (`out/tanreal_aborted_first_attempt_60_drawings.txt`: a first, slower version stopped after 60 drawings, no finding);
  `out/colsim_neighbours_v2.txt` (input: the lines of `wit_6.txt` for the ids in `out/colsim_neighbour_ids.txt`, seed 41),
  `out/colsim_random600.txt` (`colsim.py 600 43`) the motions on true drawings (`out/colsim-v1-neighbours-without-fallback.txt`:
  the first version of the neighbour run: 21 runs with unidentified arcs instead of 6, hence 30 fewer events compared, no finding).
* `out/break_*.txt`, `out/nbr_*.txt` damaged certificates and certificates offered for drawable neighbours (both checkers;
  `out/break_tan_mine.txt` is the mislabelled output of `run_offers.sh`, where every line says ACCEPTED; `out/break_tan_mine_fixed.txt`
  is the same run classified from its raw verdict column;
  `out/nbr_tan_truekey.txt` the true keys of 5 neighbours), `out/keysets.txt` the key sets of all gauges of the 83 files (equal),
  `out/control_colverify_certdir.txt` the positive control of the CERTDIR mechanism; `out/break_*_list.txt`, `out/nbr_*_list.txt` the
  lists of offered files. The offered files themselves were temporary (scratchpad) and are deleted; they are reproduced by
  `break_tan.py OUT 8 101 <ids>`, `break_col.py OUT 7 431895 309462 430372 308257`, `neighbours.py tangent|collapse OUT 1`.
  `out/colverify_originals.*`, `out/tanverify_originals.*` the repository's checkers on the original files; `out/tansearch_*.txt` the search.
