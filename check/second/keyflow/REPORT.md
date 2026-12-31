# Referee report: the class "keyflow" (35 arrangements), Section 14 of the paper

> **Note.** This report was written by an AI agent (Claude) on 29 December 2026 and is kept as it was written; "referee" and "reviewer" mean that agent. It describes the proof as it was on that day: the gaps in the text that it lists are closed
> in the present paper. Names have changed: `a6-verify/...` and `independent-check/` are now `check/second/`, `src/` is `check/first/`, `certs/` is `proofs/`, `data/` is `arrangements/` and `drawings/`. Programs named here that do not exist in this
> repository were used for comparisons and tests on that day and were not kept; the tests that were kept are in `tests/`.

Referee: a Claude agent (Anthropic), 29 December 2026, working only in `a6-verify/keyflow/`. Repository read-only at
`six-circle-arrangements` (commit 60b7646). All programs named here are in this folder; outputs are in `out/`.

## Verdict

**Gaps that can be closed.** None of them is fatal: I found no false statement that a certificate uses, no hole in the lists
of events and ends, no limit position treated with strict inequalities without justification, no cycle, and no counterexample.

* The argument of Section 14 is sound as far as I could check it. The gaps are of exposition (the arguments for the trees --
  samples modulo a prime, components, the drop step, the "flat circle" end -- exist only in the header of `degen.py`; the five
  proofs of the chain end states are prose in docstrings around machine-checked identities) and of wording (section 1.7).
  I re-derived the flat end and all five end-state proofs myself and found them correct.
* G1 (the 'none' nodes and the list of keys rest on the case enumeration and on the orientation lemma, "trusted" in 16.4)
  **is closed**: my own gauge-free enumeration of the possible keys equals the repository's for all 113 maps of the certificates.
* My own checker (`own_check.py`) accepts **35 of 35** (`confirmed.txt`), with four parts delegated to the repository's
  code: the 75 box nodes (tanverify, tangent-length certificates), the proofs of the 5 + 24 end states (fivept, touchpt/posit),
  and the modular algebra of tree states. So no arrangement of the class is confirmed *fully* independently; the delegated parts
  are what a referee of the tangent class and of touchpt/posit has to cover (I re-expanded the 16 fivept identities: all
  correct; I sampled all 5,039 posit lemmas: none refuted).
* Reality: 316,812 real motions (3,106 drawable arrangements next to the class), 55,250 tests at real degenerate positions with
  up to four triple points and 41,336 with triple points and touching circles: every first event and end the checker must
  know was on its lists; every exceptional event at a degenerate position happened only for pencils the checker refuses.
* Stage 2 cites only stage 1 (75 'map' nodes, 58 distinct maps, all in the class lists of stage 1); no file cites another file
  of the class; within a file every node uses only earlier ones. But 30 of the 58 cited maps are not confirmed by anybody
  outside the session (section 4): the class is only as good as they are.
* Forgeries (section 5): 281 offers of certificates for drawable neighbours (126 to the repository's checker, 155 to mine;
  182 distinct, fewer than the 200 distinct asked for, stopped for time): **none accepted**. 152 damaged copies: the 13 accepted
  ones are harmless (changes in tree branches that the check never visits, an unused map of 'to', moving an independent box node).

## 1. Mathematics: Sections 2, 6 (frame, keys), 4 (first events) and 14

### 1.1 Pencils, events, ends (14.1) -- checked, correct

I derived the event lists of both kinds of pencils from scratch (Q_t = Q +- t h_a h_b; h_b +- t h_a) and wrote them as code
(`kf.events`) before comparing with the repository: identical on 104,652 (map, key, pencil) instances, 418,302 events
(`t_events.py`). Points I checked by hand:

* dir 0/1: only circles other than a, b move relative to the sphere (Q_t = Q on the planes a, b), triple points and contacts
  that involve a or b are frozen. Krupp triangle <-> triple point inside <-> flips where the ball shrinks; NonKrupp where it
  grows; digons collapse where it shrinks; creations where it grows. Correct.
* dir 2/3: X_abc is fixed (it lies on L_ab), so no triangle with a and b flips; b and a never touch (pencil circles through the
  base points, or disjoint pencil). Minor [b R] changes sign iff [bR] and s[aR] have opposite signs. Correct.
  (Wording: the paper says "b passes through the triple point of c,d,e *outside* of the sphere"; the same happens, and is
  listed, for an inside triple point. Harmless.)
* A circle cannot shrink to a point before an event (it crosses another circle). Correct; confirmed by the tests
  (no motion in 316,812 had a plane tangency first).
* Lemma "ends": (a) the vanishing eigenvalue is positive, Q_t(K,K) > 0 before, F(K) < 0, future null vectors near +K and
  near -K come from the two sheets (they lie in opposite nappes of Q_t near K): two faces with opposite sides, ball growing.
  (b), (c), (d) and "all other pencils of the first kind belong to (a)" (Schur complement / signature argument): correct.
  For non-crossing a, b I checked that the side combination "adjacent to both others" is the sector of the ball between the
  two rays of l_a, l_b in the Q-orthogonal plane, and that q_t stays indefinite iff the ball grows there.

### 1.2 Keys and the case enumeration ('none' nodes, and the set of keys that must be dead)

Every 'none' node (418 of them) and the list of the keys of each of the 35 rest on the case enumeration of Section 10
("trusted" item 3 of the paper). I wrote an independent enumeration (`keys.py`, `orient.py`), gauge-free:

* K1: the key is a uniform chirotope of rank 4 on 6 elements (all 1,920 obtained from the frame with signs);
* K2: the two crossings of each crossing pair have sign vectors of sectors of the 2-plane L_ij;
* K3: the arc between them (length |K|; both arcs if |K| = 4) gives the future multiple of each inner triple point X_ijk, and the
  three lines through it must agree (and see it as inner);
* K4: the orientation lemma (Section 10.2), types xxyyzz and xxyzyz.

Proofs. K1: six forms in general position become, after a change of coordinates and positive scalings, the frame with signs
(Section 10.1); the 120 x 64 choices give exactly 1,920 chirotopes up to sign (each twice). K2: a crossing is a future null
vector of L_ij, and its signs for the other four forms are those of the sector that contains it. K3: the open angle between the
two future null vectors v, v' of L_ij (it is < pi) consists of future timelike vectors; going from v to v' it crosses each
line h_k = 0 at most once, exactly for the k that separate v and v', so it is the arc of length |K| (Hamming distance of the
sector sign vectors); the rays it crosses are the future multiples of the inner triple points X_ijk; a point inside the ball
lies on its three lines and has one future multiple, and it is inner on all three (inside the ball iff between the crossings).
K4 is the paper's Lemma 10.2, whose proof I checked (non-vanishing of
det(f_x, f_y, f_z) for both types, connectedness, independence of the extension of the chord forms). I calibrated my sign
convention on real drawings: v = sign det[h_c,h_x,h_y,h_z] * eps_x eps_y eps_z is +1 for all 28,101 + 43,932 quadruples of
3,000 drawings (`t_orient.py`), as the lemma predicts.

Result: **my key set equals the repository's in both gauges used (identity, [5,0,1,2,3,4]) for all 113 maps that occur in the
certificates** (`t_keys.py`, `t_keys2.py`; without K4 my sets are larger, so K4 is load-bearing). Hence all 418 'none' nodes are
confirmed by my code, including the 43 'none' nodes of 20 *drawable* maps. Random walks in the drawing spaces of drawable maps
found no key outside these sets and none of the keys declared absent (section 3.4).

### 1.3 Chains (14.2) -- checked, correct, with remarks

Lemma 14.3 (a)-(d) and the use of resolutions are correct. Points I checked in detail:

* (d), contact of two circles c, d of z at X_z: local model with powers of points (X_z at power eps): for eps > 0 the two
  crossings of c and d disappear when beta^2 = eps, i.e. *before* t*, and the third circle of z meets the radical axis at a
  distance O(eps) from X_z while the lens is at distance ~sqrt(eps): the lens is a face and its collapse is the first event of
  the outside resolution. So the refusal rule ("a collapse of a pair inside a z in some list -> refuse") is sufficient.
  Fourth circle through X_z: only in dir 2/3 as the minor [z+b]: refused when it can occur.
* The genericity argument needs the "alone" witnesses only for events that can appear in the list of the all-outside
  resolution (plus the touches); the code tests every event of every list, which is more than needed. Witnesses lie in the
  vector bundle over planes where the conditions are independent, which is irreducible and whose real points are Zariski
  dense, so a witness on it proves codimension 2 for the real positions too (I checked this point, which the text does not
  state).
* Ends for states: the dimension count for "K on no plane" (docstring of limit.py, 5.) is correct; it needs the X_z to be
  linearly independent, automatic for |Z| <= 3, tested at the witness for |Z| = 4.
* Lemma (a): needs the five points to be distinct real points of the sphere; this holds for realizations (two triangles of Z
  with two common circles would otherwise give a zero minor).

### 1.4 Trees (14.3) -- checked, correct, but the written proof is incomplete (exposition gap G2)

The samples modulo Pr, Hensel lifts, the components of M*, "p* is generic in M*", and the drop step are argued only in the
header of `degen.py`, and the special end "flat circle" only there ("the details are at the head of degen.py"). I re-derived
the flat end myself: for c touching a at T and b at T', Q_t|c = s(t) l_a l_b + m l^2 with l = TT'; at s = 0 the plane c meets
Q_t in the double line, so Q_t is a cone whose vertex K lies on the line TT' outside the chord; the thin cap shrinks to the
chord; hence the order a a d1..dm b b dm..d1 on c, no other vertex on the thin side, the ball shrinking along c, and two cells
near +-K on the thick side of c, opposite for all other circles, with the sides of the points of TT' beyond T'. These are
exactly the conditions of `degen.can_end` (and of my `own_check.flat_end`). The flat end is used by 5 pencils (84088: three
nodes, pencil [1,4,1], c = 0; 85507: two nodes, pencil [0,3,0], c = 5), so this part is load-bearing.
I also checked: a circle that only touches a (not b) never degenerates before Q_t does (det(C_0 - t l_a^2) is constant;
for the sphere pencil the only degenerate member before the singular time is the bitangent case).

### 1.5 Final states (14.2 end, 14.3 end, 14.4)

* fivept (5 states, 22 arrangements): the facts are strict at every realization (I went through all kinds: minor, side,
  second, causal, ball, pair, real, angle; the derivation of `causal` -- X_xyd = o' m (d(E)L - d(L)E) with one sign o' for
  the drawing, Y_d, the order ">" and its transitive closure -- I re-derived by hand). I re-did by hand the prose
  steps of all five proofs (they mix machine-checked identities with written arguments): 279344, 98346, 233621 (convexity of
  r62 and concavity of r60 in G, the endpoint arguments), 305384 (including that the row Z does not contain c, so that it may be
  evaluated at c = -1: X_045 has no u, v components) and 107525 (steps 1 to 4, also 4b, where certificate 107525_b is reused in
  a frame whose u-axis is -D: the hypotheses Aa >= Ka, cr' >= 0 by AM-GM, |c'| < 1, B > L carry over). I found no error;
  one wording slip (305384: "4 and 5 do not cross" -- they cross). I re-expanded all 16 certificate identities with my own
  code (`fivept_check.py`), see section 4.
* touchpt (24 states used, 13 arrangements): charts, facts and the posit trees are the repository's; my contribution is an
  independent soundness test of all lemmas of the posit proofs by sampling (section 4), and a reading of `posit.py`
  (pair(): all twelve combinations of bound kinds, at_zero(), the add step, elimination with x = y^e): I found no error.

### 1.6 Stage 2 cites only stage 1; no cycle

Checked by my code for every node: a 'map' citation must be in one of the class lists inherit, flow, angle, lorentz, hyp,
qlp, prod, collapse, tangent (8,726 = stage 1) and not in keyflow and not drawn. All 75 citations (58 distinct maps) pass.
Within a file every reason uses only earlier nodes. Nodes about other keyflow maps occur (e.g. the file of 113838 proves nodes of
233651, 233650, ...) but they are proved inside the file, not cited.

### 1.7 List of gaps

| # | where | gap | class | repair |
|---|---|---|---|---|
| G1 | 14.1, 'none' | rests on the case enumeration and on Lemma 10.2 (orientation), "trusted" in 16.4 | fixable, **closed** | independent enumeration K1-K4 (`keys.py`, `orient.py`) equals the repository's for all 113 maps |
| G2 | 14.3 | the arguments for samples mod p, for components after an event, for drop, and the flat-circle end are only in `degen.py` comments | fixable (exposition) | move them into the paper; I re-derived the flat end (1.4), the rest I checked against the header |
| G3 | 14.2/14.3 end | the five fivept proofs are partly prose in docstrings, partly machine-checked | fixable (exposition) | write the five proofs in the paper; all five redone by me, correct |
| G4 | 14.1 | "outside of the sphere" in the minor event | wording | "not on the sphere" |
| G5 | 14.2, Lemma (c) | the reality of the witnesses (Zariski density of the real points of the bundle) is not said | wording | one sentence |
| G6 | 14 | disconnected results of an event make the checker refuse the pencil; not said in the text | wording | one sentence (it is conservative) |
| G7 | dependence | 30 of the 58 cited stage-1 maps are not independently confirmed (list in section 4) | not a gap of this class | other referees |

## 2. The programs (read line by line)

`keyverify.py`, `limit.py`, `degen.py`, `touchpt.py`, `fivept.py`, `posit.py`. Findings:

* keyverify: 'map' accepts a map that is neither drawn nor undecided nor has a file of the class; correct in the audit
  (undecided = after stage 1), but in the repository today `data/undecided_6.txt` is empty, so run outside the audit the
  check reduces to "not drawn and no keyflow file". Equivalent here (every non-drawn map is in a class list), but the check
  should name the stage-1 lists explicitly (my checker does).
* keyverify 'rule': an event with a disconnected result raises (conservative); several isomorphisms: one dead image suffices
  (correct: drawings of A with key q correspond to drawings of C with carry(q) for *each* isomorphism).
* limit.step: tests `alone` for every event of every list and for every touch; refusals as in the text; the next state must
  have no common vertex. I found no hole.
* degen.step: refusals (minor with z, collapse in z, b through a contact, events of the state itself), uniqueness of the name
  in the first resolution, new states with common vertices dropped (they cannot be realized: two shrunk triangles with a
  common vertex would put four circles through one point). Correct.
* fivept.cases / touchpt.cases: the single case of each state, unknown signs o_i, o, o'. `posit.closed`: rows with variables
  outside the certificate are dropped (sound), x = y^square substitution (sound).
* Remarks without consequence: `Way.single` can miss a double zero with probability about 2^-59; `alone` uses 30 random tries
  (a failure only refuses); some certificates contain unused lemmas; 4 of 28 touchpt files are not used (8, 126, 154, 164);
  trees may contain branches that the check never visits (an event that is already dead at the time of the check): changes
  there are accepted, correctly (see section 5); the docstring of fivept.proof_305384 says "because 4 and 5 do not cross"
  where they cross (the fact used, k^2 > 4h, is the right one).
* The repairs after the two earlier reviews (README, 26 December) are present and effective: every fivept certificate gets
  only the rows of its own case (I captured the rows passed to each certificate); `limit.step` tests "alone" for every event
  of every resolution (the union of the lists); `touchpt` requires exactly one of 'for' and a non-zero 'dir', tests that the
  solved factor is irreducible, and tests the factors with even exponents at the samples.

## 3. Tests against real drawings (my own geometry, `sim.py`, `simmp.py`)

Paraboloid model X = (x, y, x^2+y^2, 1), Q = x^2 + y^2 - ws, circle (u,v,r) -> h = (-2u, -2v, 1, u^2+v^2-r^2) < 0 on the disc;
arrangement, discs and orientation computed from Q and the planes (validated: 300 of 300 drawings give the arrangement of
their index). Event times are roots of explicit polynomials (exact rational coefficients in `simmp.py`).

### 3.1 Motions of drawings (`t_motion.py`)

Drawings: all 10 drawable maps of the certificates that have a stored drawing, all 716 drawable arrangements one change
(flip, collapse, creation) away from the 35 or from a map of the certificates, and 2,380 of the 6,327 drawable arrangements two
changes away (`nbrs.py`, `out/near.json`): **3,106 drawings, all 102 pencils each: 316,812 motions** (`out/motion_summary.json`).
First events observed: 131,998 flips, 130,228 collapses, 38,208 creations, 10,845 minor changes; ends without event:
5,312 singular (Q_t degenerate), 221 at infinity. 2,790 motions were recomputed with exact rational event polynomials and
80 digits (events at large t, small separations). Result: **every observed first event is on the checker's list for that
arrangement, key and pencil, with the same kind, circles and face, and leads to the arrangement and key the checker computes;
every observed end is allowed by the checker's end conditions** (0 exceptions; 91 events whose result is not connected are
listed by the checker with an empty result, which makes it refuse the pencil). No circle shrank to a point first.
The same holds for my own list (kf.events).

### 3.2 Chains: degenerate positions with triple points (`t_chain.py`)

From a real drawing a random pencil is run to its first event; at a flip the motion stops with the triangle shrunk to a point
(Z grows), and from there all pencils that keep Z are tried, up to |Z| = 4. For each state and pencil: the first event of the
degenerate position (event polynomials without the identically vanishing ones), the checker's refusals, `limit.can_end`, the
lists of all resolutions and their intersection, and *every resolution as a real drawing* (Q + rS, S of least norm with
S(X_z, X_z) = +-1, r = 1e-7, 1e-9, 1e-11) with its own first event.
**207 drawings, 55,250 (state, pencil) tests** (|Z| = 0: 21,064; 1: 14,832; 2: 9,880; 3: 6,222; 4: 3,252), `out/chain_summary.json`:
* 43,366 first events with a pencil the checker accepts: in every case where the resolutions could be identified, all of them
  had this event first, with the same name, and the name was in the intersection of the lists (claim (c) of Lemma 14.3);
* 688 first events were one of the two exceptions (contact of two circles of a z at X_z, a minor that contains a z):
  **in all 688 the checker refuses the pencil** (claim (d) and the refusal rule);
* 1,176 motions ended without event: in all of them `can_end` says that this end is possible, or the pencil is refused;
* 137 tests (from 8 drawings with near coincidences) could not be decided by my numerics: some or all resolutions could not be
  identified; where they could, the first events agreed. 1,464 tests had events too close together, at t > 1e4 or t < 1e-5
  and were not evaluated.
No violation.

### 3.3 Trees: triple points and touching circles (`t_degen.py`, `t_degen2.py`)

As 3.2, but a contact of two circles (collapse or creation) also stops the motion and the two circles stay touching (W);
pencils keep Z and W as in 14.3; the checker's refusals of degen.step (minor with a z, collapse inside a z, b through a
point of contact, events of the state itself), `degen.can_end` (with the flat end) and the lists of all resolutions (triangles
turned over, digons removed) are compared with the real motion of the position and of each resolution (r = 1e-7, 1e-9, 1e-11);
the events 'meet' (b through T_w) and the flat end are computed too. Final run (`t_degen2.py`, one seed per drawing):
**300 drawings, 41,336 (state, pencil) tests** with up to |Z| + |W| = 4 (|Z|,|W| up to 3), `out/degen2_summary.json`:
* 31,514 first events with an accepted pencil: all resolutions identified had this event first with one common name, in the
  intersection of the lists, except 2 tests (below);
* 679 first events of the excluded kinds (contact at X_z, minor with a z, b through T_w): **all 679 refused by the checker**;
* 590 ends without event: all allowed by `can_end` or refused;
* 49 tests undecided (resolutions not identified), 1,122 not evaluated (events too close, t > 1e4 or t < 1e-5), 84 numerical
  failures of my arrangement extraction.
* The 2 remaining tests (drawing 82445, one state at depths 3 and 4) have resolutions with different first events. I looked at
  this state: its three points of contact T_02, T_14, T_03 and the contact of 1 and 5 lie within 5e-4 rad of each other, so my
  least-norm resolution S (which must separate three almost equal points) is huge and r S is not a small change; the test is
  not valid there. I count them as undecided, not as violations.
An earlier run (`t_degen.py`, 41,604 tests, a resolution size fixed at 1e-7) had 7 apparent disagreements; all disappeared with
smaller resolutions and with the refusal by can_end taken into account (rerun of those drawings, 4,456 tests, `out/degen2_bad.jsonl`).
No violation.

### 3.4 Keys of real drawings (`t_keywalk.py`, `t_orient.py`)

Random walks in the drawing spaces (small moves of the six circles that keep the labelled arrangement) of the 10 drawable maps
of the certificates that have a drawing and of 90 drawable neighbours of the class: 100 drawings, 154,714 accepted moves,
206 distinct (map, key) pairs met. **None of them is outside my key set (= the repository's), and none is a key that a
certificate declares absent ('none') or dead.** The orientation lemma (K4) held in all 72,033 quadruples of 3,000 drawings.

## 4. My own checker (`own_check.py`) and the final-state certificates

`own_check.py` re-checks every node of every file with my code: arrangements (read with the repository's labelling, validated
by canonical forms against arr_6), keys (K1-K4), events and ends (`kf.events`, `own_can_end` incl. states and the flat end),
isomorphisms and the transport of keys, the chain steps (`own_step`, own witnesses `alone` for "one event alone"), the tree
steps (`own_dstep`, `own_drop`: special faces, resolutions, refusals, names, uniqueness, new states), the matching of the last
state with the lemma (`same_state`), the order of the nodes, 'map' only for stage-1 arrangements, and that all keys of the
arrangement are dead at the end. Delegated to the repository: box nodes (`tanverify.part`), the proofs of the final states
(`fivept.proved`, `touchpt.proved` and its sample test), and the modular algebra of tree states (`degen.free`, `Way.single`,
`follow`, `fresh`).

**Result: 35 of 35 accepted** (`out/own_check.json`, `confirmed.txt`). Nodes: 418 none, 75 map, 75 box, 51 rule,
26 limit (chains), 60 degen (trees with 353 pencil steps and 15 drops, 5 of them with a flat circle). Lemmas used: fivept
98346, 107525, 233621, 279344, 305384; touchpt 0 3 5 6 12 13 16 18 19 20 21 22 23 24 33 44 63 95 112 120 128 145 158 165.

Cited stage-1 maps (58), of which 30 are **not** confirmed by the independent check of 28 December
(`independent-check/results/my_unconfirmed.txt`): 81910 84113 84139 84157 84473 84812 84927 85158 85323 89127 89196 93730
94482 100855 109159 113423 113834 113926 232940 320404 320454 320488 324120 324126 324806 333957 414178 442904 442905 450599.
The keyflow exclusions of the files that cite them are only as good as these.

Final-state certificates:
* fivept (`fivept_check.py`): the 16 identities re-expanded with my own reduction of the rows (factors of one sign and even
  powers removed, loose rows without even factors) and my own sum: **16 of 16 correct**, every coefficient of every sum
  negative. Each certificate uses only rows of its own case. 98346 has no certificate file (coefficient positivity after
  substitutions, checked in fivept.py; I redid its argument by hand).
* touchpt (`posit_sample.py`): all 5,039 lemmas of the 29 cases of the 28 files tested by random points and local search
  for a common point of their facts (each lemma claims there is none, all facts strict): **no lemma refuted**.
  `rows_sample.py` does the same for all rows of a case (the facts after the case split; they must have no common point):
  8 of the 29 cases done (lemmas 0, 3, 5 (two cases), 6, 8, 12, 13), no point found, closest margin -8.7e-08 (lemma 6);
  stopped for time.

## 5. Forgeries (`forge.py`)

Damaged copies of the 35 files (key changed, node deleted, order changed, reason replaced by 'none', a map removed from
'to', rule pencil changed, a 'map' citation replaced by a keyflow arrangement, chain step pencil / lemma / step changed, tree
pencil / lemma / branch changed) and the certificate of each class member offered for up to six drawable arrangements one change
away from it (`out/forgeries.jsonl`, 531 in all). Each is checked in a directory with the other 35 files, one at a time.
* the repository's keyverify.py: 253 forgeries tested: 126 certificates offered for drawable neighbours, **0 accepted**; 127 damaged certificates (chain-lemma 4, chain-pencil 4, chain-step 4, delete 14, key 14, map 11, order 14, pencil 5, to 13, tree-branch 10, tree-lemma 10, tree-pencil 10, why 14), 13 accepted.
  - accepted: n=51 84971 tree-pencil (node 30 at (0, 0, 0) pencil -> [2, 2, 0]): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=52 84971 tree-lemma (node 30 at (0, 0, 0, 0, 0) lemma -> 112): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=53 84971 tree-branch (node 30 at (0, 0, 0, 0) a branch deleted): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=62 85507 order (last node first): the moved node is a 'box' node, which uses no other node: harmless
  - accepted: n=80 94479 to (node 28 first map of to removed): the removed map 89127 is not the image of any event of the node (trace): harmless
  - accepted: n=98 97866 tree-pencil (node 65 at (0,) pencil -> [3, 4, 1]): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=99 97866 tree-lemma (node 65 at (0, 0, 0, 0, 'then', 0, 0) lemma -> 0): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=100 97866 tree-branch (node 65 at () a branch deleted): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=124 100953 order (last node first): the moved node is a 'box' node, which uses no other node: harmless
  - accepted: n=155 107525 order (last node first): the moved node is a 'box' node, which uses no other node: harmless
  - accepted: n=168 113424 order (last node first): the moved node is a 'box' node, which uses no other node: harmless
  - accepted: n=183 113833 order (last node first): the moved node is a 'box' node, which uses no other node: harmless
  - accepted: n=198 113837 order (last node first): the moved node is a 'box' node, which uses no other node: harmless
* my own_check.py: 180 forgeries tested: 155 certificates offered for drawable neighbours, **0 accepted**; 25 damaged certificates (chain-pencil 1, delete 2, key 2, map 2, order 5, to 5, tree-branch 2, tree-lemma 2, tree-pencil 2, why 2), 11 accepted.
  - accepted: n=51 84971 tree-pencil (node 30 at (0, 0, 0) pencil -> [2, 2, 0]): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=52 84971 tree-lemma (node 30 at (0, 0, 0, 0, 0) lemma -> 112): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=53 84971 tree-branch (node 30 at (0, 0, 0, 0) a branch deleted): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=62 85507 order (last node first): the moved node is a 'box' node, which uses no other node: harmless
  - accepted: n=80 94479 to (node 28 first map of to removed): the removed map 89127 is not the image of any event of the node (trace): harmless
  - accepted: n=98 97866 tree-pencil (node 65 at (0,) pencil -> [3, 4, 1]): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=99 97866 tree-lemma (node 65 at (0, 0, 0, 0, 'then', 0, 0) lemma -> 0): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=100 97866 tree-branch (node 65 at () a branch deleted): the change is in a branch that the check never visits (trace: the root pencil alone kills the node): harmless
  - accepted: n=124 100953 order (last node first): the moved node is a 'box' node, which uses no other node: harmless
  - accepted: n=155 107525 order (last node first): the moved node is a 'box' node, which uses no other node: harmless
  - accepted: n=198 113837 order (last node first): the moved node is a 'box' node, which uses no other node: harmless

Drawable neighbours: 182 distinct certificates offered for drawable arrangements were tested by at least one checker (99 by both); none accepted.
About a third of the refusals of drawable offers by either checker come from a missing node file of a box node (shallow);
the others are refusals by the motion logic itself (an event not excluded or not dead, an end possible, a key the neighbour has).
The runs were stopped for time before all 531 were done by both checkers (the checks of the big tree files take minutes each).
Traces: `trace_tree.py`, `trace_to.py`, `out/trace_*.txt`. No damaged certificate that matters was accepted, and no certificate was
accepted for a drawable arrangement.

## 6. What I took on trust

* The tangent-length certificates of the 75 box nodes (26 files): checked only by the repository's `tanverify.py` (my run
  re-executed it and it accepted them). This is the tangent class's checker; it needs its own referee.
* The derivation of the facts in `fivept.facts`/`causal` and `touchpt.facts` and the sign enumeration `cases` (I checked the
  causal relations by hand; the previous reader tested 441,177 facts on real positions); the charts of touchpt.
* The posit proofs as proofs (I read posit.py and sampled every lemma; I did not re-implement the elimination).
* The modular-arithmetic part of degen.py (samples, Hensel lifts, components, resultants) -- argued in its header, which I read
  and found correct, not re-implemented.
* The 58 cited stage-1 arrangements (30 of them unconfirmed by anybody outside the session).
* `angdump4` for the labelling (validated), python-flint, numpy, mpmath.

## 7. Files (all in `a6-verify/keyflow/`)

| file | what |
|---|---|
| `kf.py` | labelled arrangements, faces, flip/collapse/create, events and ends of the pencils, isomorphisms, keys |
| `keys.py`, `orient.py` | key enumeration K1-K4 |
| `own_check.py` | my checker of the certificates; result `out/own_check.json`, log `out/own_check.log`; `confirmed.txt` |
| `sim.py`, `simmp.py` | geometry of positions and motions (float, and exact coefficients + 80 digits) |
| `t_events.py` | my lists vs the repository's lists |
| `t_motion.py`, `nbrs.py` | real motions; `out/motion_near.jsonl`, `out/motion_miss.jsonl`, `out/motion_summary.json`, `out/near.json` |
| `t_chain.py` | real states with triple points; `out/chain_near.jsonl`, `out/chain_summary.json` |
| `t_degen.py` | real states with touching circles; `out/degen_near.jsonl` |
| `t_keys.py`, `t_keys2.py`, `t_orient.py`, `t_keywalk.py` | keys; `out/keysets.json`, `out/mykeys.json`, `out/keywalk.jsonl` |
| `fivept_check.py`, `posit_sample.py`, `rows_sample.py` | final states; `out/fivept_check.log`, `out/posit_sample.log`, `out/rows_sample.log` |
| `forge.py` | forgeries; `out/forgeries.jsonl`, `out/forge_REPO.jsonl`, `out/forge_OWN.jsonl` |
| `scan_trees.py` | statistics of the trees (flat circles etc.) |
| `t_degen2.py`, `degen_summary.py`, `dbg82445.py` | final run of the tree-state test (smaller resolutions, can_end refusals), its summary, the analysis of the 2 undecided tests |
| `trace_tree.py`, `trace_to.py`, `forge_summary.py`, `forge_reasons.py`, `finish_report.py` | analysis of accepted forgeries; `out/trace_*.txt` |
| `queue_*.sh` | the order in which the long runs were started (at most two processes) |
| `out/repo_keyverify.out` | the repository's checker on the 35 (all accepted, 17 min) |
| `amap.h`, `tool.cpp`, `geom.py`, `bin/tool` | helpers copied from independent-check (canonical forms) |
