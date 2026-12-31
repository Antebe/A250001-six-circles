# Referee report: the motion rules ("flow", 2,084 arrangements) and the inherited cases

> **Note.** This report was written by an AI agent (Claude) on 29 December 2026 and is kept as it was written; "referee" and "reviewer" mean that agent. It describes the proof as it was on that day: the gaps in the text that it lists are closed
> in the present paper. Names have changed: `a6-verify/...` and `independent-check/` are now `check/second/`, `src/` is `check/first/`, `certs/` is `proofs/`, `data/` is `arrangements/` and `drawings/`. Programs named here that do not exist in this
> repository were used for comparisons and tests on that day and were not kept; the tests that were kept are in `tests/`.

Part reviewed: `six-circle-arrangements/paper/s4.tex` (Section 6, "Exclusion I: five-circle parts and motions of circles"),
with Section 2 (`s2.tex`) and Section 16 (`s7.tex`, from line 97); the programs `src/flow.cpp` and `src/inherit.cpp` of the
repository (commit 60b7646, read-only) and `independent-check/flow.cpp`, `flow2.cpp`, `ops.h`, `amap.h`.
Date: 29 December 2026. All my programs, copies and outputs are in this folder; nothing outside it was changed.

## 0. Verdicts

| rule | verdict |
|---|---|
| inherit (five-circle parts) | **complete** |
| outward (all planes away from the centre) | **complete** |
| inward (all planes towards the centre) | **complete** |
| shrink (one circle in the pencil with limit point O) | **complete** |
| pencil (turn C towards A about their crossings) | **complete** |
| pivot (turn C about two of its vertices) | **complete** |
| edge motions (parallel motion; edge pivot) | **complete** |
| common to all: Lemma 6.1 (first events) | **complete after short repairs**: L1 (why the configuration at t* lies on an event set; coincident circles) is a missing routine step, closed in §2.1; L2–L5 are wording |

"Complete" means: I read every step, the steps that the text leaves out are short and I wrote them out (§2), and the
statements survived a falsification test with real circles (§3). No rule fails; I found no counterexample. The gaps I found
are all of the kind "wording / missing routine step"; none is fatal and none needed a change of a program or of a list.
Not proved by me: that the programs compute the lists that the text describes. This is supported by (i) the two
independent programs giving identical lists on all 2,084 + 898 open arrangements (§4.1), (ii) the real first events of
52 million motions (about 52,000 stored drawings and 8,468 random configurations) always lying in the program's list for
the instance (§3), and (iii) my own reading of the text, applied to the same real events, accepting all of them (§3).

**Falsification test (§3), per rule, motions / failures:** shrink 701,568 / 0; outward 199,392 / 0;
inward 199,392 / 0; pencil 2,744,800 / 0; pivot 10,417,456 / 0; parallel motion 5,399,414 / 0; edge pivot 32,377,584 / 0.
No motion of a used instance ended without a change; 56 motions (outward 1, pencil 2, pivot 22, edge pivot 31) could not be
decided in double precision; near-simultaneous first events (next event within 10^-10 relative: 45 in the main run, 41 in
the final runs) were repeated after a small perturbation of the drawing and then, except for a few counted among the 56,
had a single first event that passed all checks; no T' was an excluded arrangement; no instance of a drawn arrangement had only excluded targets. A negative
control (motions run the wrong way) is detected in all shrink, pencil, pivot and parallel motions and in 98.7% of the
edge-pivot motions.

Findings that matter beyond the verdicts (details in §2.7 and §4):

1. **Only two of the seven rules are needed.** From the non-flow classes, the rules *inward* and *edge pivot* alone already
   give all 2,084 flow arrangements; each of the other five rules (shrink, outward, pencil, pivot, parallel motion) can be
   dropped, also all five together. So, besides the seeds, the soundness of the flow class rests on Lemma 6.1, Section 6.3
   (inward) and the edge-pivot paragraph of Section 6.6, plus the list programs for these two rules. (For the 175 that follow
   from the confirmed seeds, outward is needed as well, for one arrangement.)
2. **A wrong number in Section 16.5** (`s7.tex`, line 145, "What an independent reader could do first"): "an independent program for the flow rules, which with the
   inherited cases and the certificates of Section 7 accounts for 8,267 of the 8,761 exclusions". The rules give
   **7,800**, not 8,267 (inherit 4,652 + angle 1,531 + 1,617 by the rules; checked with both programs). 8,267 is
   4,652 + 1,531 + 2,084, i.e. it assumes that the whole flow class follows from inherit + angle; 470 flow arrangements need
   other certificates.
3. **Fixed points.** (a) Seeds = the 7,842 angle-covered arrangements (Lean) + 21 hyp: the rules derive 175 more
   (160 of the flow class, 15 of the lorentz class); 1,817 of the 2,084 flow arrangements are then confirmed, **267 are not**
   (the same 267 as in `independent-check/results/my_unconfirmed.txt`). (b) Seeds = all non-flow classes: exactly the
   2,084 of `data/flow_nonreal_6.txt` (also without the key-flow class). The repository program, run in a sandbox, gives the
   same in both cases.
4. **Key flow depends on flow:** 11 of the 35 key-flow certificates cite (as "excluded by another proof") flow arrangements
   that are among the 267 (`out/keyflow_needs_flow.txt`). The order of the proof is acyclic (stage 1 / stage 2), but a
   referee of key flow has to know that these citations are confirmed only when the certificates behind them are.

## 1. What I did

1. Read Sections 2, 6, 16 and the two programs; wrote out the missing steps of every proof (§2).
2. Wrote my own implementation of the seven motions from the text (`src/geo.h`, `src/geotest.cpp`): circles as unit
   vectors of R^{3,1}, every motion as an explicit one-parameter family (elliptic, hyperbolic or parabolic pencil, or the
   scaling of the planes), the times of all possible events in closed form, the first one, the map just before and just
   after it built from the circles, and comparisons with the lists of the programs (§3).
3. Recomputed the inherited class with my own program (`src/inherit_check.cpp`): **4,652, equal to `data/inherit_6.txt`.**
4. Fixed points for seeds (a) and (b), for all 128 subsets of the rules and all 64 subsets of the unconfirmed
   certificate classes, and the dependence of the 267 (§4), from the lists of `flow2.cpp` and, as a check, with the
   repository program `src/flow.cpp` itself run in sandboxes `out/repo_*` (inputs as read-only links, outputs as new files).

## 2. The proofs, rule by rule

Notation as in the paper: T a connected arrangement of n = 6 pseudocircles, D(T) ⊂ 𝒞^n the open set of its labelled
drawings, a motion Φ_t, t* the first time at which Φ_t(x) is not a drawing of T. Gap classes: **fatal** (the statement is
false or the proof cannot be repaired), **fixable** (a real step is missing; repair given), **wording** (the step is
routine or only the formulation is imprecise).

Checklist (details below; "test" = §3):

| rule | well defined, stays among circles until t* | a first change exists, t* attained | list of first events complete | single event (genericity) justified | T' from the code |
|---|---|---|---|---|---|
| outward | yes, for t < 1/max(abs h_i) | yes: the circle with the largest abs h_i vanishes at a point on no other circle | yes (§2.3) | yes, M = 𝒞^n | yes (test: 0 wrong of 199,392) |
| inward | yes, t ∈ (0, 1] | yes unless T is of great type (rule not used then) | yes (§2.3) | yes, M = 𝒞^n | yes (0 of 199,392) |
| shrink | yes, all s ≥ 0 (strictly nested circles) | yes: C ends as a small circle around O | yes (§2.4) | yes, M = 𝒞^n, O fixed | yes (0 of 701,568) |
| pencil | yes, θ before C = A | yes, by the condition (vertex or circle in W) | yes (§2.5) | yes, M = 𝒞^n | yes (0 of 2,744,800) |
| pivot | yes, all circles through p ≠ q | yes, before the contact with A at p | yes (§2.6) | yes, marked manifold of dim 3n | yes (0 of 10,417,456) |
| parallel motion | yes, all s ≥ 0 | yes (always, even without the condition) | yes (§2.6) | yes, M = {C ∋ w} | yes (0 of 5,399,414) |
| edge pivot | yes, all circles through w1 ≠ w2 | yes, by the condition (vertex or circle off C) | yes (§2.6) | yes, M = {C ∋ w1, w2} | yes (0 of 32,377,584) |

In all rules a cited arrangement is excluded earlier (§2.7); the perturbation of Lemma 6.1 is a perturbation of the starting
drawing inside the manifold M of the motion (not of the path), so it respects the constraint of the moving circle.

### 2.1 Lemma 6.1 (first events) and the frame of all rules

The argument is correct: the event sets (three given circles through one point; two given circles touching) are analytic
hypersurfaces, smooth where nothing else degenerates; distinct ones meet in codimension ≥ 2; (x,t) ↦ Φ_t(x) is a submersion,
so the starting points whose path meets a set of codimension ≥ 2 form a null set; D(T) is open, so a good starting point
exists; at t* the configuration lies on exactly one hypersurface at a smooth point, both sides are configurations of circles
in general position, so the arrangement on the far side is drawable. For the restricted manifolds (C through w or through
w1, w2; the pivot manifold with marked points) the event sets that contain C are hypersurfaces of M because they also
contain a circle that is free in M; event sets without C are never reached by the path of a generic x (those circles do not
move); the fixed points w, w1, w2, p, q lie on no other circle and stay so. I checked the dimension count of the pivot
manifold (3n) and that turning C about p and q is a diffeomorphism of it.

Gaps:

* **L1 (wording/fixable, short).** The proof never says why y = Φ_{t*}(x) lies on an event set at all, and that t* exists.
  Repair: the set J of parameters with Φ_t(x) ∈ D(T) is open (D(T) open, Φ continuous) and contains the start; if its
  complement is not empty (this is what each rule proves), t* = inf of the complement is attained and y ∉ D(T). If y had no
  triple point, no tangency and no two equal circles, its arrangement would be constant near y, hence equal to T, a
  contradiction. Two equal circles (c = ±c') form a set of codimension 3 in 𝒞^n and of codimension ≥ 2 in the restricted
  manifolds (the other circle is free); it is avoided like the other bad sets. (In the pencil motion C_t = A only at t = 1,
  after t*.) So y lies on an event set, and by the genericity on exactly one, at a smooth point.
* **L2 (wording).** The lemma asks for "a local diffeomorphism of M" and t ∈ [0,1). Several motions are defined only on an
  open part of M (scaling: |t h_i| < 1; pencil: C and A cross; shrink: O in the disc of C) and use other parameter intervals
  ([1, ∞), (0, 1], [0, π), [0, ∞)). The proof works verbatim on the open domain of (x,t) ↦ Φ_t(x); this should be said.
* **L3 (wording).** The vanishing of a circle (outward scaling, shrink) is not an event of the lemma; it is the end of the
  parameter interval, and each rule shows that the first event comes before it. Fine, but the lemma's list of "exactly one
  of (a), (b)" holds only on the open interval.
* **L4 (wording).** "by Lemma 3.1 T' is drawable iff all components are": Lemma 3.1 is stated for plane arrangements, T' lives
  on the sphere. Only the trivial direction (a drawing of T' gives drawings of its components) is used for exclusions; the
  other direction only stops a rule from firing. No consequence.
* **L5 (wording).** "(in particular if the list is empty)" is valid only together with the condition of each rule that an
  event must happen; this condition is stated for every rule, and the programs apply exactly these conditions (checked).

### 2.2 Inherited cases (§6.1)

Removing a circle from a drawing of T gives a drawing of T − c; if T − c is one of the four undrawable five-circle
arrangements (mirror images included, since the canonical code identifies them), T is undrawable. `inherit.cpp` only
compares *connected* T − c; this is enough, because the four are connected. My own recomputation (`src/inherit_check.cpp`,
canonical form of the independent check): 4,652 arrangements, the same set as `data/inherit_6.txt`. The four five-circle
arrangements 331, 356, 487, 648 are proved undrawable in Lean (`lean/CircleCount/FiveCircles.lean`, see `lean/ANGLES.md`);
I did not re-check that proof. All 4,652 are also covered by the Lean angle theorem. **Complete.**

### 2.3 Scaling all planes (§6.3): outward, inward

Write circle i as {n_i·x = h_i}. The lines L_ij = plane_i ∩ plane_j and the points X_ijk = plane_i ∩ plane_j ∩ plane_k
(generic: they exist) move as t·L_ij, t·X_ijk. Circles i, j cross iff L_ij meets the open ball, touch iff it is tangent to
the sphere; three circles pass through one point iff the triple point is on the sphere. Hence the only possible events are:
pair (i,j) at t = 1/d(0, L_ij), triple (i,j,k) at t = 1/|X_ijk|. Since |X_ijk| ≥ d(0, L_ij), a triple point needs its three
pairs to cross at that moment, automatically. Outward (t ↑): pairs with d < 1 (crossing) become tangent and then disjoint
(collapse of the small digon, a face of T just before); pairs with d > 1 never meet; triples with |X| < 1 (Krupp, by
Section 2) reach the sphere once, NonKrupp ones never; the small triangle is a face of T. The motion stays among circles up
to t = 1/max|h_i|; just before, that circle is a small circle around a point that lies on no other circle (generic), so it
crosses nothing; T is connected, so an event happens before. Inward (t ↓ 0): the reverse; at small t the configuration
is near the great circles n_i·x = 0 (simple, all pairs crossing, all triples Krupp, since three planes through 0 meet inside
the ball); so if T is not of this type an event happens. Lists: outward = flips of Krupp triangles + collapses of all
digons; inward = flips of NonKrupp triangles + all creations of non-crossing pairs with edges on a common face. Both
programs implement exactly these lists; `flow2.cpp` skips the inward rule for the "great" type (all pairs cross, all
triples Krupp), the repository program skips such arrangements for all rules, which is only weaker (no open arrangement is
of this type). **Both complete.**
(Only wording: "points tX and lines leave the ball" should say that the distance of t·L_ij from the centre is
t·d(0, L_ij), and that h_i ≠ 0 and the n_i in general position are generic.)

### 2.4 Shrinking one circle (§6.4)

c(s) = (c − s·o)/√(1 + 2s|⟨c,o⟩|), s ≥ 0, with o the null vector of O and ⟨c,o⟩ < 0 (O in the disc of the chosen side).
For every point p: ⟨p, c(s)⟩·√(…) = ⟨p,c⟩ + s|⟨p,o⟩| increases in s, so the closed discs are strictly nested, decrease to O
and sweep the disc D_s minus O exactly once; C stays a proper circle for all s. At the end C is a small circle around O,
which lies on no other circle, so C crosses nothing; T is connected, so an event happens. The three cases of the paper's
proof (triangle ahead, the digon argument with the closed disc of C_{t*}, a touched circle lies in all D_t) are correct.
**Complete.**

### 2.5 Turning one circle towards another (§6.5, pencil)

The family is the elliptic pencil through v1, v2: c(θ) = cos θ·c + sin θ·e, e = (a − kc)/√(1−k²), k = ⟨c,a⟩, from θ = 0 to
θ_A = arccos k (or to θ_A − π, the other direction). For θ in the open interval, C_θ ≠ A, so C_θ ∩ A = {v1, v2} (two
distinct circles meet in at most two points): no event involves A at other points, no triangle with an edge on A can flip,
and C and A never touch. Every point of the open double sector W lies on exactly one C_θ, so a vertex of two other circles
in W, or a whole circle in W crossing neither C nor A, is reached before the end: the condition of use is right. The
"ahead" argument for digons is right. **Complete.** (Remark, not a gap: circles that cross exactly one of C and A inside W
would give further valid conditions; the programs do not use them, which is sound.)

### 2.6 Pivot, parallel motion, edge pivot (§6.6)

*Pivot.* The family is the elliptic pencil through p, q, half a turn. The C–A contact happens only at p (a circle through p
that touches A elsewhere would meet A with multiplicity 3), the C–B contact only at q; both happen within the half turn;
just before the contact at p the second crossing of C and A is close to p, and since no other circle comes near p, C and A
bound a digon — T has none, so the first event is earlier. The two arcs of C between p and q move to opposite sides (in the
model p = 0, q = ∞ the two rays of a line turning about 0). Events at faces of C on the swept side of the arc of their
C-edge; creations there. The argument with the marked manifold (§2.1) is right. **Complete.**

*Parallel motion.* Parabolic pencil c(s) = c + s·w (w null, on e1); it stays a circle through w tangent to C at w and sweeps
side X. Flips and collapses need a small C-edge, which cannot contain w, hence not at e1; creations also at e1. **Complete.**
Remark: the condition "a vertex off C or a whole circle on the side X" is not needed — as s → ∞ the circle shrinks to w,
which lies on no other circle, so C ends crossing nothing and an event always happens. Using the condition is sound.

*Edge pivot.* Elliptic pencil through w1, w2 on e1, e2 (e1 = e2 allowed). Half a turn sweeps every point except w1, w2
once, so a vertex off C or a whole circle not crossing C forces an event (and without it none need happen: arrangement 267,
five disjoint circles that all cross C, found by the audit of 26 December). e1 and e2 are split by
w1, w2 into parts that move to both sides: creations at e1, e2 on both sides, no flips/collapses there (a small C-edge
cannot contain w1, w2), all other edges on the side swept by their arc. When e1 = e2 the short arc lies inside e1 and all
other edges are on the long arc — this is what both programs do. **Complete.**

### 2.7 The fixed point (§6.7) and the order of the proof

Each exclusion uses only arrangements excluded earlier (the iteration marks an arrangement only when every target of one of
its lists is already marked; a list containing T itself never fires while T is open). The certificates of the classes
angle, lorentz, hyp, qlp, prod, collapse, tangent are checked without citations; key flow (stage 2) cites only stage-1
exclusions, and the flow class is reached without key flow (§4.2). So there is no circular citation. **Complete.**

## 3. Falsification test on real drawings

### 3.1 Method (`src/geo.h`, `src/geotest.cpp`)

For a drawing (a line of `data/wit_6.txt`, or six random circles, §3.3), after a random Moebius map:

1. The map of the drawing is built from the circles (crossing points in R^3, order on each circle, enter/leave), in the
   conventions of `amap.h`; the rotation at every vertex is checked geometrically to be counterclockwise. Its canonical code
   must give back the index of the drawing (all but 2 of 40,000 drawings passed; the 2 have a near triple point in double
   precision and were skipped).
2. The instances and lists are computed by the code of `flow2.cpp` (copied into `src/lists.h`; the only change is that each
   instance records its parameters). These lists are the repository's lists as well (§4.1).
3. For every instance the motion of the paper is set up from its parameters: S — pencil with limit point O, O uniform in
   the cap of the chosen side; O, I — scaling of the planes (3 Moebius normalizations per drawing); P — elliptic pencil
   through v1, v2 from c to ±a, direction = the one that sweeps the double sector of the instance; V — elliptic pencil
   through the two vertices, half a turn, direction so that the arc of the instance goes to its side; L — parabolic pencil
   tangent to C at a random point w of e1; E — elliptic pencil through random points w1 ∈ e1, w2 ∈ e2 (w1 before w2 if
   e1 = e2), half a turn.
4. All possible events are computed in closed form: the moving circle through each vertex of two other circles, the
   moving circle touching each other circle (both solutions), for scaling all triples and pairs, and the end of the motion
   (circle vanishing, C = A, half turn). The first one is taken. If the next one is closer than 10^-10 relative, the drawing is
   perturbed (same map) and the instance repeated ("simul-retry").
5. The map at τ*−δ must be the map of T itself ("premap"; this would catch a missed event), the map at τ*+δ gives T'.
6. The event is identified in the map of T from the geometry just before it (the triangle at the vertex that is hit, the digon
   of the lens, the two edges that touch), the program's operation (`op_flip`, `op_collapse`, `op_create`) is applied, and
   the result must be T' ("op-mismatch").
7. (i) my implementation of the text's lists (function `paper_ok`, written from §6 of the paper, not from the programs) must
   accept the identified event; (ii) T' must be a target of the instance in the program's list; (iii) T' must not be one of
   the 8,761 and must not contain one of the four bad five-circle arrangements; and every instance of the drawn
   arrangement must have a target that is not excluded ("dead instances").

Negative control (`NEG=1`, `out/geotest_neg1.txt`): the same motions run in the opposite direction, but checked against the
list of the original instance: on 100 drawings, every one of the 1,200 shrink, 5,094 pencil, 20,376 pivot and 9,972
parallel motions is reported, and 53,467 of the 54,164 edge-pivot motions (the others have their first event at e1 or e2,
where the list allows both sides, or a T' that is in the list anyway). So the test does see wrong lists.

### 3.2 Numbers

Main run: 40,000 random lines of `data/wit_6.txt` (seed 11; 39,998 distinct arrangements used), every instance that the
programs generate, 3 normalizations for outward/inward (`out/geotest_main.txt`; anomalies rerun in `out/geotest_main_rerun.txt`).
"Failed checks" are the checks of §3.1 that failed persistently (premap, op-mismatch, paper, list, T' excluded or bad five,
dead instance); first-attempt failures that disappeared are explained in §3.5.

| rule | motions | first event = flip / collapse / creation | no event | failed checks | undecided (numerical, §3.5) |
|---|---|---|---|---|---|
| shrink | 479,976 | 317,726 / 126,190 / 36,060 | 0 | 0 | 0 |
| outward | 119,994 | 39,761 / 80,232 / 0 | 0 | 0 | 1 |
| inward | 119,994 | 96,075 / 0 / 23,919 | 0 | 0 | 0 |
| pencil | 2,000,352 | 1,254,238 / 560,250 / 185,862 | 0 | 0 | 2 |
| pivot | 7,662,744 | 5,570,129 / 1,702,711 / 389,866 | 0 | 0 | 14 |
| parallel motion | 3,908,212 | 2,905,542 / 714,943 / 287,727 | 0 | 0 | 0 |
| edge pivot | 21,588,476 | 14,751,653 / 5,520,860 / 1,315,944 | 0 | 0 | 19 |
| all | 35,879,748 | | 0 | 0 | 36 |

In particular: every real first event was of a kind and at a face that the text allows (i), every T' was in the program's
list for the instance (ii), no T' was one of the 8,761 or contained a bad five-circle arrangement, and no instance of any of
the 39,998 drawn arrangements had only excluded targets (iii). The outward and inward flips agree with the Krupp status of
their triples, the pivot never met its special contact first.

### 3.3 Random circles, second sample, focused test

Three further runs with the final version (`src/geotest.cpp` = binary `geotest2`):

* **second sample** (`out/geotest_second.txt`): 10,000 other random lines of `wit_6.txt` (seed 12), 9,998 arrangements,
  9,001,724 motions;
* **random circles** (`out/geotest_random.txt`): 15,000 configurations of six random caps (centre uniform on the sphere,
  angular radius uniform in (0.25, 1.35)); 8,468 are connected and usable, they realize 3,157 different arrangements, and
  **none of them is one of the 8,761** (a direct check of all exclusions against random drawings); 3,880,178 motions, with
  far more creations than in the stored drawings;
* **focused** (`out/geotest_IOE.txt`): only the two rules on which the flow class rests (§4.2) and outward, 3,000 drawings
  (seed 14), 8 Moebius normalizations for the scaling rules, every edge-pivot instance twice with other points w1, w2.

Motions per rule, all runs together (52,039,606):

| rule | main (40,000 drawings) | second (10,000) | random circles (8,468) | focused (3,000) | all | first event flip / collapse / creation |
|---|---|---|---|---|---|---|
| shrink | 479,976 | 119,976 | 101,616 | – | 701,568 | 443,786 / 182,431 / 75,351 |
| outward | 119,994 | 29,994 | 25,404 | 24,000 | 199,392 | 68,283 / 131,108 / 0 |
| inward | 119,994 | 29,994 | 25,404 | 24,000 | 199,392 | 146,593 / 0 / 52,799 |
| pencil | 2,000,352 | 501,250 | 243,198 | – | 2,744,800 | 1,673,847 / 735,908 / 335,043 |
| pivot | 7,662,744 | 1,931,808 | 822,904 | – | 10,417,456 | 7,529,343 / 2,218,524 / 669,543 |
| parallel motion | 3,908,212 | 978,878 | 512,324 | – | 5,399,414 | 3,936,895 / 952,368 / 510,151 |
| edge pivot | 21,588,476 | 5,409,824 | 2,149,328 | 3,229,956 | 32,377,584 | 21,887,142 / 8,099,364 / 2,391,047 |

In the three final runs: **no failed check** of any kind (premap, op-mismatch, paper, list, T' excluded, bad five, dead
instance), no motion without an event, and 20 motions undecided for numerical reasons (V 8, E 12: two fixed points of a
pencil closer than double precision allows, or a neighbourhood with features below 10^-6), one shrink motion decided only
after a perturbation (a lens too thin to be found in double precision). Over all runs 56 of 52 million motions are
undecided (outward 1, pencil 2, pivot 22, edge pivot 31), all for numerical reasons, none with a wrong answer.

### 3.4 The conditions of the rules are needed (`src/geotest_nt.cpp`, `out/geotest_notrig.txt`)

The same test with the instances that the programs leave out because the condition that forces an event fails
(1,500 drawings, run with an intermediate version of the program, before the last two numerical improvements of §3.5;
the numbers are illustrations, not part of the verdicts): pencil without a vertex or circle in W: 574 of 4,624 motions reach C = A without any event (the others
have events, all in the list); parallel motion without the condition: 12,962 motions, every one has an event (a collapse) in
the list — the condition is indeed superfluous (§2.6); pivot about a vertex of a C–A or C–B digon: in 686 of 281,824
motions no attempt passed the checks (in 75 attempts the contact of C with A at p, or with B at q, came first; in 1,274 the
first event was not in the list) — the hypothesis "no digon with A or B" is needed. No arrangement of the sample lacks the
condition of the edge pivot (vertex or circle off C), so the unconditioned edge pivot was not tested.

### 3.5 Simultaneous events, motions without change, numerical limits

No motion of an instance that the programs use ended without a change. Near-simultaneous first events (next event within
10^-10 relative) occurred 45 times in the main run; each was repeated after a perturbation of the drawing, and all but the
cases below then had a single first event that passed all checks. The only coincidence that survived all six attempts is
one edge-pivot motion of the second sample (arrangement 341874: the moving circle through a vertex of circles 1, 3 and
touching circle 3 at the same computed time 4.9·10^-8, in a drawing with features of 2·10^-5 and the pencil through two
nearby points); it is counted among the numerically undecided cases. No structural coincidence (one forced by the
constraint of a motion) was seen.

In the main run (version `src/geotest_v1.cpp`) 27 motions failed a check at the first attempt and passed after the
perturbation, and 60 stayed undecided. All 78 drawings concerned were run again with the final version and the same random
choices (`out/geotest_main_rerun.txt`): no failure; the first-attempt failures were (a) the identification of the face in very
thin triangles (two triangles at the hit vertex; the final version decides by the tangent rays and, where the geometry is
below double precision, by the result), (b) 10 edge-pivot motions in which w1 and w2 were within 10^-5 of each other, so that
the direction of the pencil was decided wrongly in double precision (the final version checks the direction at both arc
midpoints and refuses such motions). 36 motions in 34 drawings remain undecided for numerical reasons only: 20 pencils
through two points of edges that are closer than double precision allows, 16 events whose neighbourhood contains features
below 10^-6 (the drawing's smallest separation is 10^-6 or less). None of them gave a wrong answer; they gave none.

## 4. Fixed points and the dependence on the other classes

Input: the lists of `flow2.cpp` (mode `sets`) for all 8,761 excluded arrangements, `out/flow2_sets_8761.txt.gz`
(2,604,234 lists; only the 631,588 lists whose targets all lie in the 8,761 can ever fire). Programs: `src/fixpoint.py`,
`src/fixpoint2.py`, `src/fixpoint3.py`, `src/depends.py`, `src/claim8267.py`. Check with the repository program itself:
`src/repo_flow` (= `src/flow.cpp` of the repository, compiled from the copy in `copy/repo/`, run with
`EDGEPIN=1 EDGEPIVOT=1 PIVOT=1` as in `audit.py`) in sandboxes `out/repo_a`, `out/repo_b`, `out/repo_c`.

### 4.1 The two programs compute the same lists

For every one of the 2,084 arrangements of case (b) and the 898 open arrangements of case (a), the family of successor
sets of the repository program (`DUMPLISTS`, `out/repo_b_lists.txt.gz`, `out/repo_a_lists.txt.gz`) equals that of `flow2.cpp`,
for outward, inward and the one-circle rules together (`src/compare_lists.py`, `out/compare_lists_[ab].txt`: 6,252 and 2,694
(arrangement, kind) pairs, 0 differences). Run on seeds (b) in its sandbox, the repository program writes a
`flow_nonreal_6.txt` that is identical, line by line, to `data/flow_nonreal_6.txt` (rounds 1673, 269, 105, 32, 5).
On drawn arrangements: 3,000 random drawn arrangements were made "undecided" in a sandbox (`out/repo_d`, all 8,761 as
excluded): the repository program excludes none of them (round 1: 0), the control of §6.7 on this sample. Their lists
(`out/repo_d_lists.txt.gz` against `out/flow2_sets_drawn3000.txt.gz`): 8,847 of 8,884 (arrangement, kind) pairs have equal
families; in the other 37 the repository has supersets (its pivot lists add creations at every edge of C on a face, also at
an edge that moves away from the face); every minimal set of the repository contains a set of `flow2.cpp`
(`out/compare_lists_d_minimal.txt`), so every exclusion that the repository program can make is also made with the lists
that §3 tested.

### 4.2 Case (b): seeds = all non-flow classes

Seeds: inherit 4,652, angle 1,531, lorentz 116, hyp 21, qlp 66, prod 173, collapse 18, tangent 65, keyflow 35 (6,677).
**The rules derive exactly the 2,084 arrangements of `data/flow_nonreal_6.txt`** (8 rounds), list `out/fix_b_derived.txt`.
The same 2,084 without the 35 key-flow seeds (key flow is stage 2). Repository program: the same.

Which rules are needed (`out/fixpoint_rulesets.txt`, all 128 subsets of the rules): the only minimal sufficient set is
**{inward, edge pivot}**; edge pivot alone gives 2,067, inward alone 103, pencil alone 1,996, parallel 1,982, pivot
1,629, shrink 219, outward 2. Leaving out one rule loses nothing except for inward (−17) and edge pivot (−15).

### 4.3 Case (a): seeds = what is confirmed outside the flow class

Seeds: the 7,842 arrangements of `lean/angle_covered_6.txt` (inherit 4,652, angle 1,531, lorentz 2 and 1,657 of the flow
class) and the 21 of `data/hyp_nonreal_6.txt` (7,863). The rules derive **175** more (`out/fix_a_derived.txt`): 160 of the
flow class and 15 of the lorentz class. Of the 2,084 flow arrangements, **1,817 are then confirmed (1,657 by a Lean angle
certificate, 160 by the rules) and 267 are not** (`out/flow_not_confirmed.txt`; equal to the 267 "flow:shrink" of
`independent-check/results/my_unconfirmed.txt`). Repository program in a sandbox: the same 175. Rules needed for the 175:
minimal sufficient sets {outward, inward, edge pivot}, {outward, inward, pencil, pivot}, {outward, inward, pencil, parallel}.

Section 16.5 claims 8,267 for "the flow rules with the inherited cases and the certificates of Section 7". With the
classes inherit + angle (6,183 seeds) the rules give 1,617 more, **7,800 in all** (repository program in `out/repo_c`: the
same 1,617); with hyp 7,859; with lorentz and hyp 8,174. (With the larger Lean angle-covered set and hyp: 8,038, as in the
independent check.)

### 4.4 The 267: which certificates they need

`out/depends.txt` gives for each of the 267 every minimal set K of unconfirmed certificate classes (lorentz, prod, qlp,
tangent, keyflow, collapse) such that the arrangement follows when the certificates of K are confirmed, and for each K one
minimal set of certificate arrangements (index:class) that suffices together with the confirmed seeds (found from a
derivation and reduced greedily; other minimal sets may exist). A key-flow certificate is counted only together with the
arrangements it cites (`out/keyflow_cites.txt`, from the nodes "map" of `certs/keyflow/*.json.gz`), which are followed
through; without this, key flow would seem to confirm 44 of the 267, partly by circular citations (key flow 556005 cites
81910, which it would then "confirm").

How many of the 267 follow if one class is confirmed (`out/class_subsets.txt`, all 64 subsets):

| confirmed class | prod | tangent | lorentz | collapse | qlp | keyflow | prod+tangent | all but keyflow | all |
|---|---|---|---|---|---|---|---|---|---|
| of the 267 | 242 | 80 | 37 | 29 | 11 | 1 | 259 | 267 | 267 |

`out/seed_alone.txt`: for each unconfirmed certificate arrangement, the members of the 267 that follow from it alone
(224 certificate arrangements confirm at least one on their own: prod 107, lorentz 45, tangent 34, qlp 29, collapse 6,
keyflow 3; 324359 (prod) alone confirms 26). 157 of the 267 have a single minimal class set, 110 have two to five
alternatives. The most frequent: "prod" only (144 arrangements), "prod or tangent" (35), "collapse or prod or tangent" (13),
"lorentz or prod or tangent" (12).

Key flow and flow: `out/keyflow_needs_flow.txt` lists the 11 key-flow certificates that cite flow arrangements among the
267 (14 such arrangements: 81910 84157 84812 85158 89127 100855 109159 113926 232940 320404 320454 324120 333957 442905).

## 5. What I proved myself, what I took on trust

Proved (checked by hand, written out in §2): Lemma 6.1 with the repairs L1–L5; the event lists and the "an event must
happen" conditions of all seven motions; the inherited-case argument; the acyclicity of the fixed point.

Computed myself, with programs of my own: the motions on real circles and their first events (§3, `src/geo.h`,
`src/geotest.cpp`, in double precision with closed-form event times; not exact arithmetic, but every number in §3 comes
with the internal checks "map just before = T" and "predicted = observed T'"); the inherited class (`src/inherit_check.cpp`);
the fixed points and the dependence analysis (`src/fixpoint*.py`, `src/depends.py`) from the lists.

Taken on trust (not checked by me):
* that the programs compute the lists described in the text. Tested, not proved: two independent programs agree exactly,
  every real first event in my test lies in the program's list, and the lists never exclude a drawn arrangement. I read
  `ops.h`/`flow2.cpp` closely and the list parts of `flow.cpp`; I did not read `enum.cpp` or the canonical form of `arrlib.h`.
* the canonical forms (`amap.h` `canon`, used to identify T') and the list `data/arr_6.txt` (confirmed by the independent
  check);
* the undrawability of the four five-circle arrangements (Lean, `FiveCircles.lean`) and the drawable status of the other
  980 (used only to block rules);
* the certificate classes that serve as seeds (other referees);
* standard facts of real-analytic geometry used in Lemma 6.1 (images of sets of codimension 2 under a submersion are null
  sets, distinct irreducible hypersurfaces meet in codimension 2).

## 6. Files (all in this folder)

Programs (`src/`):
* `geo.h` — circles in R^{3,1}, map of a drawing (with a geometric check of the rotation at every vertex), random Moebius maps.
* `geotest.cpp` — the falsification test, final version (binary `geotest2`); `geotest_v1.cpp` (binary `geotest`) is the
  version of the main run of §3.2; the final version adds the random-circle mode, the options `GEOLINES`, `ONLY`, `REPS`,
  `NEG`, the identification of the face in very thin triangles by tangent rays (and by the result where the geometry is
  below double precision), and the check of the direction of the pencils through two points; `geotest_nt.cpp` + `lists_notrig.h` — the same with
  the instances without their condition (§3.4).
* `lists.h` — the lists of `flow2.cpp`, copied, with the parameters of each instance recorded (diff: only that).
* `inherit_check.cpp` — the inherited class.
* `fixpoint.py` (cases (a), (b)), `fixpoint2.py` (one rule left out), `fixpoint3.py` (all 128 rule subsets), `depends.py`
  (the 267), `claim8267.py` (Section 16.5), `compare_lists.py`, `compare_lists2.py` (the two programs' lists),
  `keyflow_cites.py` (citations of the key-flow certificates).
* `repo_flow`, `flow2_bin` — the repository's `src/flow.cpp` and `independent-check/flow2.cpp`, compiled from the copies in
  `copy/` (byte-identical to the originals); `inherit_check`, `geotest`, `geotest2`, `geotest_nt` are my binaries.
* `copy/` — unchanged copies of the reviewed programs (`independent-check/amap.h`, `ops.h`, `flow.cpp`, `flow2.cpp`,
  `fix2.py`, `fix4.py`; `copy/repo/`: the repository's `flow.cpp`, `arrlib.h`, `circmap.h`, `sub.h`, `inherit.cpp` and the
  `compat` header).

Outputs (`out/`): `geotest_*.txt` (tests), `fix_a_derived.txt`, `fix_b_derived.txt` (the two lists of §4),
`flow_not_confirmed.txt` (the 267), `depends.txt`, `class_subsets.txt`, `seed_alone.txt`, `keyflow_cites.txt`,
`keyflow_needs_flow.txt`, `fixpoint_*.txt`, `compare_lists_*.txt`, `claim8267.txt`, `inherit_mine.txt`, `classes.txt`
(class of each of the 8,761), `main_anomaly_lines.txt` (lines of `wit_6.txt` rerun), `flow2_sets_8761.txt.gz` (lists of all 8,761), `repo_[abd]_lists.txt.gz`, `flow2_sets_drawn3000.txt.gz` (gzipped; the
scripts read the unpacked files), sandboxes `repo_a`–`repo_d` with logs.

To repeat (from this folder; `D=/tmp/six-circles/six-circle-arrangements/data`; flags as in `independent-check/FINDINGS.md`):

    clang++ -O2 -std=c++17 -Xclang -fopenmp -I/opt/homebrew/opt/libomp/include -L/opt/homebrew/opt/libomp/lib -lomp -o src/geotest2 src/geotest.cpp
    OMP_NUM_THREADS=3 src/geotest  $D/arr_6.txt $D/arr_5.txt $D/wit_6.txt out/classes.txt 40000 11 3     # main run (v1)
    env GEOLINES=out/main_anomaly_lines.txt src/geotest2 $D/arr_6.txt $D/arr_5.txt $D/wit_6.txt out/classes.txt 40000 11 3   # its anomalies again
    OMP_NUM_THREADS=3 src/geotest2 $D/arr_6.txt $D/arr_5.txt $D/wit_6.txt out/classes.txt 10000 12 3     # second sample
    OMP_NUM_THREADS=3 src/geotest2 $D/arr_6.txt $D/arr_5.txt RANDOM out/classes.txt 15000 13 3           # random circles
    env ONLY=IOE REPS=2 src/geotest2 $D/arr_6.txt $D/arr_5.txt $D/wit_6.txt out/classes.txt 3000 14 8    # inward, outward, edge pivot
    env NEG=1 src/geotest2 $D/arr_6.txt $D/arr_5.txt $D/wit_6.txt out/classes.txt 100 7 1                 # negative control
    src/geotest_nt $D/arr_6.txt $D/arr_5.txt $D/wit_6.txt out/classes.txt 1500 21 1                       # without the conditions
    src/flow2_bin sets $D/arr_6.txt $D/arr_5.txt out/excluded_8761.idx > out/flow2_sets_8761.txt      # or: gunzip -k out/flow2_sets_8761.txt.gz
    python3.13 src/fixpoint.py out/flow2_sets_8761.txt out/classes.txt /tmp/six-circles/six-circle-arrangements/lean/angle_covered_6.txt $D/hyp_nonreal_6.txt out
    python3.13 src/depends.py  out/flow2_sets_8761.txt out/classes.txt /tmp/six-circles/six-circle-arrangements/lean/angle_covered_6.txt $D/hyp_nonreal_6.txt out/keyflow_cites.txt out
