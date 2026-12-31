# Referee report: the algebra of the tree states (Section 14.3, "Trees with triple points and tangencies")

> **Note.** This report was written by an AI agent (Claude) on 29 December 2026 and is kept as it was written; "referee" and "reviewer" mean that agent. It describes the proof as it was on that day: the gaps in the text that it lists are closed
> in the present paper. Names have changed: `a6-verify/...` and `independent-check/` are now `check/second/`, `src/` is `check/first/`, `certs/` is `proofs/`, `data/` is `arrangements/` and `drawings/`. Programs named here that do not exist in this
> repository were used for comparisons and tests on that day and were not kept; the tests that were kept are in `tests/`.

Second referee for the class "keyflow": a Claude agent (Anthropic), 29 December 2026, working only in `a6-verify/treestates/`.
Repository read-only at `six-circle-arrangements` (commit 60b7646). Subject: the part that the first referee (`../keyflow/REVIEW.md`,
sections 1.4 and 6) had delegated to the project's code: samples modulo a prime, components, events one at a time, the component
after an event, the drop step, the flat-circle end, the matching with the final states. Object: the 60 nodes with `why == "degen"`
in 13 certificates (353 pencils, 15 drops, 69 final states, 5 pencils with a circle that touches a and b).

## Verdict

**Gaps that can be closed, and they are closed here.** I found no false statement, no wrong component, no event that is missed,
no counterexample. All eight claims are true. What was missing is

* one small hole in the logic of the program (G1: a sample at which a polynomial of degree 2 has lost two degrees proves
  nothing about double zeros). It does not matter for the 60 nodes: the degree is the full one at every sample of every step.
  It can be closed in the program by changing one token (`>` to `!=` in `degen.Way.f`); the changed program accepts all 60 nodes;
* proofs. The header of `degen.py` states the right facts, but for several of them the reason is missing or is only a hint
  (G2-G8). `TREES.tex` contains complete proofs of all of them.

`confirmed_nodes.txt`: **60 of 60 nodes** are confirmed by my own program, with samples modulo three new primes and,
independently of any prime, **with exact rational arithmetic**.

A simplification came out of this: no event polynomial that is followed ever factors, and in 90 of the 92 patterns (Z, W) the
component is the obvious one (a vector bundle over the planes and the points of contact); in the other two (six conditions on one
circle) it is the one parametrized by the chart of the final state (the dimensions agree: 30 and 27). So all components that occur are
absolutely irreducible and have many rational points, and nothing has to be "followed" at all (Remark at the end of `TREES.tex`).

## The eight claims

| | claim | result | proof |
|---|---|---|---|
| 1 | one sample modulo p, with independent forms, determines a component; "not 0 at the sample" implies "not 0 at generic points"; real realizations | true **over Q** (over C the sample determines the component only up to conjugation, which is enough, because the polynomials have rational coefficients). A real realization is a smooth point; near it the real points are Zariski dense in the component, and generic ones are dense | Lemmas "samples", "real points" |
| 2 | a pencil keeps the component | true (G_a x M is irreducible over Q because G_a is geometrically irreducible) | "Pencils that keep a state" |
| 3 | events come one at a time | true, if the degrees at the sample are the full ones (G1). With this condition zeros at infinity need no separate argument. Zeros at t = 0 do not occur since p realizes the state; polynomials that vanish identically are refused; the excluded events are in the table | table of events, Lemma "one at a time" |
| 4 | the component after an event; Hensel; factors | true. A zero that is not in F_p is itself the proof that f_x does not factor (the local ring at the sample is integrally closed), so any other sample with a rational zero represents the only component; if it could factor, both zeros of one sample represent all components | Lemma "component after an event" |
| 5 | all resolutions exist; their first event is the one of the position | true, with exactly the three stated exceptions, and in each of them the refused event is in the list of a resolution | Lemma "first event" |
| 6 | the drop step | true; the independent conditions (one for each z, two for each w) put p on the closure of the vector bundle; the new component contains generic real points on both sides near p | Lemma "giving up a condition" |
| 7 | the flat-circle end; no other ends | true; complete proof with estimates; the list of ends is complete | Lemmas "ends", "flat circle" |
| 8 | the last state and the test in touchpt.py | true: every number in the test is a rational function on M whose denominators are tested, so "not 0 at the sample" passes to generic points; the facts hold at p with >= as limits and strictly because they are not 0 | Lemma "final states" |

## Gaps (all closed)

| # | where | gap | repair |
|---|---|---|---|
| G1 | `Way.single`, `Way.f`, `follow` | "no double zero" is tested for the polynomial as it is at the sample. If its degree there is smaller than the bound n by 2, the test says nothing about generic points (c(1+ut)^2 with u = 0 at the sample); in the same way `follow` takes the largest degree seen at samples for the true one. Probability about 2^-59, but not a proof | require the full degree at every sample. True in all steps (5,252 polynomials in each of the three runs with all branches, 4,192 in the two others). `cross_repo.py strict`: degen.py with `if f.degree() != n: raise Bad` accepts all 60 nodes |
| G2 | header 2(b), `spread` | "if we change the sample in an irreducible family it stays on M" is argued as if in characteristic 0; the family only exists modulo p (the rank of the conditions could drop there) | argue in the special fibre of the scheme over Z_(p): Lemma "samples" (c) |
| G3 | header 4 | "a discriminant that is the square of a function on M is a square at this point too" needs that the local ring at the sample is integrally closed | it is regular: Lemma "samples" (a) |
| G4 | header 1 | existence of generic real points near a real point: only asserted | Lemma "real points" (identity theorem, conjugate components, Baire) |
| G5 | header 5 | "by 4. their first event is x too" ignores the functions that vanish identically or have double zeros at p (Q at X_z, the discriminants of W, of two circles of a z, triples with two circles of a z or a w) | Lemma "first event": complete list of these functions |
| G6 | header 6, flat circle | "the thin side shrinks to the segment", "two cells near K and -K on the other side of c", "K is not on the segment" are asserted | Lemma "flat circle" with estimates |
| G7 | header 7, `drop` | that generic positions of the *new* component exist near p on the wanted side, and that the new component has the right dimension, is not said | Lemma "giving up a condition" |
| G8 | touchpt.py, 1.-2. | why the test may be made after a renumbering and a change of discs; why all tested numbers are functions on M that are defined at the sample | Lemma "final states" |
| G9 | paper, 14.3 | contains only a sketch of all this | `TREES.tex` |

Suggested change of the program (one line, the certificates stay as they are; `degen_G1.patch`): in `degen.py`, `Way.f`,
`if f.degree() > n: raise Bad(...)` -> `if f.degree() != n: raise Bad(...)`. (For pencils with a = b, which do not occur in the trees, the
bound of the event "plane c" would be too large if c touches a; the strict test would then refuse the pencil, which is safe.)

## What my program checks (`trees.py`, `states.py`, `alg.py`, `chart.py`; no import from the repository)

* `alg.py`: positions, X_z, T_w, all event polynomials with entries that are polynomials in t (cofactors, Pluecker coordinates,
  adjugates; degen.py interpolates bordered determinants), the structural factors, the exact degrees, the test "one at a time",
  samples of a component, the components after an event. Field: F_p or Q.
* `states.py`: special faces, cells of the position, resolutions, refusals, possible events, all ends (written from the proofs),
  the matching of states. From the first referee only: `kf.py` (labelled arrangements, flip/collapse/create, the list of
  events of one drawing).
* `chart.py`: the charts of the final states, written from the description of the format, and their test.

| run | field | pencils | result |
|---|---|---|---|
| `run_p1` | p = 1141850822633925337, needed branches | 282 | 60 of 60 |
| `run_p2_all` | p = 655928563216236703, all branches | 353 | 60 of 60 |
| `run_p3_all` | p = 828478878274496681, all branches | 353 | 60 of 60 |
| `run_q1` | Q, needed branches | 282 | 60 of 60 |
| `run_q2_all` | Q, all branches | 353 | 60 of 60 |

Per run with all branches: 5,252 event polynomials, each with exactly the predicted degree; 312 flips and contacts with a new
component (217 with f_x of degree 2, all irreducible; 95 of degree 1), 50 changes of a minor; 15 drops, all with independent
conditions; 69 final states (24 different); 5 pencils with a circle c that touches a and b (84088 nodes 11, 16, 34: excluded by the order on
c and by the cells near +-K; 85507 nodes 50, 54: excluded only by the cells near +-K, so this part of the lemma is needed).

*Modulo p*: random numbers at the root, samples followed through every event; irreducibility from a sample with a non-square
discriminant (at most 12 samples were needed). *Over Q*: at every state a new random rational point of its component, no
following; f_x irreducible because its discriminant is not a square in Q at a rational point; the new component identified by a
rational point of it that lies on the old one. So the algebra of all 60 nodes is proved without any prime number (as far as my
program and FLINT are right).

Comparisons with the repository (not part of the confirmation):
* `cross_repo.py`: degen.py and my program have the same possible events and the same next states in all 282 pencils that are visited;
* `cross_poly.py`: the same 5,252 event polynomials up to constants, the same degree bounds, in all 353 pencils; 312 samples of
  `degen.follow` are regular points of the component that I find;
* `cross_facts.py`: my charts of the 24 final states and their equations are the ones of touchpt.py; the polynomials of its facts
  (93 to 152 per state) are not 0 at my samples over three primes and over Q (96 samples).

## Attempts to break it

**(a) Real degenerate positions** (`realgeo.py`, `t_real.py`, `t_next.py`). Positions with exact rational coordinates: triple points and
contacts are exact, all signs are certified (rational numbers or balls). Patterns (Z, W) of the trees with their pencils, random patterns, and
patterns with a circle that touches a and b; up to |Z| + |W| = 6. For each position all resolutions p + rR as exact drawings.
* `t_real.py`: 10,771 positions, **148,458 tests** (position, pencil), 603,144 motions of resolutions; `out/summary.txt`:
  * 118,368 ordinary first events (flips, collapses, creations, minors, in all four directions): every resolution had the same first
    event with the same circles and sides, it was in the list of every resolution, and where the pencil is accepted (68,073) it was
    among the possible events;
  * 9,159 exceptional first events (3,848 contacts at an X_z, 1,943 fourth circles at an X_z, 3,368 times b through a T_w): the pencil was
    refused in all cases; in the second series (3,499 of them) I also checked that the event named in the lemma is in the
    list of a resolution: always;
  * 20,931 ends without an event (17,951 cones, 766 wedges, 1,926 strips, 10 discs, 278 flat circles; 11,355 with contacts): all among the ends
    that the conditions allow. No circle became a point first.
* `t_next.py`: 10,624 times the next state after an event (backwards from an exact position with the extra condition, so that the
  event time is rational) and 5,232 times the state after giving up a condition, both signs: always the state that the rules give.
* `cross_ends.py`: at 21,578 (state, pencil) pairs of random real states my end conditions, those of the first referee and those of
  degen.py are the same.
No violation in any of these. (States with a disconnected resolution or two faces of the same name were left out; the checkers refuse them.
In the first small run 12 apparent disagreements came from an error of mine in naming the side of a flip; corrected.)

**(b) Factors.** Of the 3,186 event polynomials of degree 2 in the 353 pencils 112 are reducible (`factor_scan.py`, 40 samples each): all are of
the kind "circle c becomes a point", for a circle c with a special point on a and one on b; these are never followed. All
polynomials of flips, contacts and of det Q_t are irreducible, after the structural factors are taken out (b through X_z: 280 cases;
the flat circle: 5). So there is never a second component to follow.

**(c) Damaged trees** (`forge_trees.py`): 1,541 trees with one change at a place that the proof uses (another pencil, the opposite pencil, a branch
deleted, another final state, a wrong event, another drop, a step left out, a foreign subtree, a changed key): 1,503 refused.
All deleted branches (159), wrong events (155), wrong final states (135), wrong drops (33) and opposite pencils (180) were refused. The 38 accepted ones are
other complete proofs of the same true statement, mostly shorter (a step that is not needed left out; another pencil after which no event is
left; once the same tree for another key): the rational engine and the repository's checker accept all 38 as well (`forge_accepted.py`).

**Real positions and the facts of the final states** (`facts_real.py`): for each of the 24 final states exact real positions with the same (Z, W) (and
another arrangement) on the same component, 70 in all: the facts that `touchpt.facts` derives for the state read off my geometry, 20,794 in all,
are true and strict there, for one choice of the unknown signs. This supports, but does not prove, the derivation of the facts.

## What I proved myself

Everything in `TREES.tex`: samples and components, real generic points, the table of events and its completeness, one event at a time, the
first event of the resolutions with the three exceptions, the component after an event, the ends (with a uniform formula for det Q_t
that includes touching circles), the flat circle, the drop step, the matching with the final states, the induction over the tree.
The fragment compiles in the paper without undefined references (`compile.sh`, tectonic with its local cache; for this test only, the table and
the figure are set in normal size, because the fonts of the small sizes are not in the cache). It is about nine pages long.

## What I took on trust

* the list of the possible first events of one *drawing* (`kf.events`, first referee; equal to the repository's on 104,652 instances by his
  test); in my tests it contained every observed first event of every resolution;
* the nodes before a tree node in the same file (reasons none, map, box, rule, limit) are taken as dead;
* the final states themselves: the derivation of the facts in `touchpt.facts` (only tested, see above) and the proofs that they have no common
  solution (`posit.py`);
* `angdump4` for the labelling (validated against `arr_6.txt` with the first referee's canonical form); python-flint for polynomials
  and factorization, numpy only to find positions.

## What I did not do

* I did not re-check nodes of other kinds, nor the 22 arrangements with chains (`limit.py`).
* I did not re-derive the facts of touchpt.py or the elimination proofs; my result for the leaves is only: the last state is the one of the
  lemma, and the lemma may be applied to the component.
* No formalization; the lemmas of `TREES.tex` have been read by nobody else.
* The reality tests are tests. For a resolution "r small" means r = 1e-24, and 1e-48, 1e-96 if the first try was not in the limit range.

## Files

| file | what |
|---|---|
| `TREES.tex` | the complete text for Section 14.3; `compile.sh` puts it into a copy of the paper |
| `confirmed_nodes.txt` | file, number of the node in "nodes" (from 0); made by `make_confirmed.py` |
| `alg.py`, `states.py`, `chart.py`, `trees.py` | my checker; logs `out/run_*.jsonl`, `out/stats.txt` |
| `realgeo.py`, `t_real.py`, `t_next.py`, `facts_real.py`, `summary.py` | exact real positions and the tests with them; `out/real*.log`, `out/next*.log`, `out/facts_real*.log`, `out/summary.txt` |
| `factor_scan.py`, `forge_trees.py`, `forge_accepted.py` | factors, damaged trees; `out/factor_scan.log`, `out/forge_*` |
| `cross_repo.py`, `cross_poly.py`, `cross_facts.py`, `cross_ends.py` | comparisons with the repository (and with the first referee's program); `out/cross_*.log` |
| `degen_G1.patch` | the one-line change of degen.py |
