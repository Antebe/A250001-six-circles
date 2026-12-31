# Product-relaxation certificates checked in Lean

The non-drawability certificates `proofs/prod/<id>.json.gz` (format and semantics: `check/first/prodverify.py`) are
re-checked by an executable checker written in Lean, whose soundness is proved in Lean.  This file says what is
formally checked, what is still trusted, how to regenerate and rebuild, and how long it takes.

## Files

| file | content |
|---|---|
| `ProdCheck/Check.lean` | executable checker for cases certified by **cones** (no Mathlib): sparse polynomials in `u`, term polynomials, dense expansion of the identity, bisection trees, parser of the token format |
| `ProdCheck/Box.lean` | executable checker for cases certified by **boxes in toric charts**: charts, chart substitution `g = x^E`, division by `x^low`, box substitution `x = (a + b y)/d`, Bernstein multipliers, cube cover, chart cover |
| `CircleCount/ProdCert/Sound.lean` | real-valued semantics of the terms and soundness of the cone checker |
| `CircleCount/ProdCert/SoundBox.lean` | soundness of the box checker and of the chart-level argument |
| `ProdCheck/Split.lean` | executable checker for chart boxes certified by **trees** (`split`, `cut`, `flip`, `boxes` of `tree_refute` / `flip_refute`): regions, the exponent matrix after a split, polynomial charts `x = X(w)` below a reflection, region cover, the case check `checkSCase`, parser of the tree data |
| `CircleCount/ProdCert/SoundSplit.lean` | soundness of the tree checker and the case-level statement for cases with trees |
| `CircleCount/ProdCert/Data/` | **generated, git-ignored**: `C<id>.lean` (cases by cones), `B<id>.lean` (cases by charts; `B<id>_<n>.lean`, one module per case, for the four largest files), `S<id>.lean` (cases by charts whose boxes carry trees; `S<id>_<n>.lean` per case above the size cap), `All.lean` (index + corollaries) |
| `lean/tools/export_cert_lean.py` | streaming exporter JSON → integer-token string literal (and the index); `--trees` for the tree data |
| `lean/tools/lean_certs.sh` | regenerate all data and check every module, one Lean process at a time |

`ProdCheck` is a separate Lake library with `precompileModules = true` (`lakefile.toml`): its code is compiled to a
shared library, so `native_decide` in the data modules runs the checker natively (certificate 324020: 1.9 s instead
of 12.6 s in the IR interpreter).  It imports nothing beyond Lean core.  `CircleCount.lean` imports the two soundness
modules `Sound`, `SoundBox`; `SoundSplit` is built by `lean_certs.sh` and imported by `Data/All.lean` when there are `S`
modules; the data modules are not part of the default build.

## What is formally checked

**Semantics** (`Sound.lean`, all over `ℝ`, written as in prodverify.py): `planeG order g t c` (planes 0..3 coordinate,
4 = (1,1,1,1), 5 = `H5`, coordinate `c` = signed sum of the gaps between symbol 0 and symbol `c+1` of the chamber
`order`), `cofR` (cofactor vector of three planes = triple point `XG`), `QR q x y` (the quadric
`Σ q_ab (x_a y_b + x_b y_a) [a<b] + q_aa x_a y_a`, `q 0..9` in the order `PAIRS`), `termG order g q t` for the term
kinds `L`, `D`, `N`, `A` (nappe), `R` (signature), `S` (square), `termR order M u q t = termG order (M u) q t` on a cone,
`TermPos t v` (`0 < v`, or `0 ≤ v` for `R`, `S`).  For boxes: `chartU E x` (gaps `g_a = Π_j x_j^(E a j)` of a chart
point) and `boxX bx y` (`x_j = (a_j + b_j y_j)/d_j`, the box `lo < x < hi` for `0 < y < 1`).

Independent cross-checks of the semantics (exact integer polynomials, Lean `#eval` against prodverify's own functions):
the term polynomials of the Lean checker are **identical** to prodverify's `Terms.get` for all 3309 terms of certificates
207192, 233435, 84779 (L, D, N, A terms), and the box polynomials `G_term(q, y)` (`boxGs`: chart substitution, division,
box substitution) are **identical** to prodverify's `box_terms` for all 60 boxes of certificates 323005 and 329653
(27825 coefficients; nappe terms, half-cube boxes `[0,1/2]×[0,1]²`, `[1/2,1]×[0,1]²`).  The case headers read back by the
Lean parser (gauges, chambers, signs, kinds, entry counts) match the JSON of 207192, 233435, 84779.

**Theorems** (no `sorry`; `#print axioms` gives `propext, Classical.choice, Quot.sound` for all of them):

```lean
-- one cone g = M u of a chamber: the identity Σ c u^μ term(q; M u) = 0 expanded and checked
theorem ProdCert.checkCone_sound (order : List ℕ) (c : Cone) (h : checkCone order c = true)
    (q : ℕ → ℝ) (u : Fin 4 → ℝ) (hu : ∀ j, 0 < u j) :
    ¬ ∀ e ∈ c.entries, TermPos (c.term e) (termR order c.M u q (c.term e))

-- a case by cones: every cone refuted, the cones cover the chamber (bisection tree), hence:
-- for every quadric q, an open set U of gap vectors g > 0 at which all terms of all cones are positive is empty
theorem ProdCert.checkCase_sound (cs : Case) (h : checkCase cs = true) : CaseRefuted cs
--   CaseRefuted cs := (∀ c ∈ cs.cones, ConeRefuted cs.order c) ∧
--     ∀ (q : ℕ → ℝ) (U : Set (Fin 4 → ℝ)), IsOpen U → (∀ g ∈ U, ∀ t, 0 < g t) →
--       (∀ g ∈ U, ∀ c ∈ cs.cones, ∀ e ∈ c.entries, TermPos (c.term e) (termG cs.order (gN g) q (c.term e))) → U = ∅

-- one box of a chart: the identity Σ c y^β (1-y)^(k-β) G_term(q, y) = 0 expanded and checked
theorem ProdCert.checkBox_sound (order : List ℕ) (E : Array (Array ℕ)) (bx : Box) (h : checkBox order E bx = true)
    (q : ℕ → ℝ) (y : Fin 3 → ℝ) (hy : ∀ j, 0 < y j ∧ y j < 1) :
    ¬ ∀ e ∈ bx.entries, TermPos (bx.term e) (termR order I4 (chartU E (boxX bx y)) q (bx.term e))

-- a case by charts: charts cover the chamber, each chart's closed boxes cover the unit cube, the chart coordinates
-- give back the gaps (telescoping exponents), every box refuted; hence for every quadric q, an open set U of gap
-- vectors g > 0, closed under g ↦ s g (s > 0), at which all terms of all boxes are positive, is empty
theorem ProdCert.checkBCase_open (cs : BCase) (h : checkBCase cs = true) (q : ℕ → ℝ) (U : Set (Fin 4 → ℝ))
    (hU : IsOpen U) (hpos : ∀ g ∈ U, ∀ t, 0 < g t) (hscale : ∀ g ∈ U, ∀ s : ℝ, 0 < s → (fun t => s * g t) ∈ U)
    (hterms : ∀ g ∈ U, ∀ ch ∈ cs.charts, ∀ bx ∈ ch.boxes, ∀ e ∈ bx.entries,
      TermPos (bx.term e) (termR cs.order I4 g q (bx.term e))) : U = ∅

-- the two case-level statements talk about the same values
theorem ProdCert.termR_I4 (order : List ℕ) (g : Fin 4 → ℝ) (q : ℕ → ℝ) (t : Term) :
    termR order I4 g q t = termG order (gN g) q t

-- whole files (the string literal of a data module):
theorem ProdCert.checkStr_sound (s : String) (h : checkStr s = true) : ∃ c, parse s = some c ∧ CertRefuted c
theorem ProdCert.checkBStr_sound (s : String) (h : checkBStr s = true) : ∃ c, bparse s = some c ∧ BCertRefuted c
```

**Trees** (`SoundSplit.lean`).  A box of a chart may carry a tree instead of an identity: `split [a, b]` (on a region with
`lo_a = lo_b = 0`, `hi_a = hi_b`: where `w_a ≤ w_b` the coordinates `v` with `w_a = v_a v_b`, `w_b = v_b`, region `hi_a := 1`,
and the same with `a`, `b` exchanged), `cut [a, c]` (`lo_a < c < hi_a`), `boxes` (closed boxes covering the region, each
with a plain identity), `flip b` (`hi_b ≤ 1`, region in `[0, ∞)³`: `w_b = 1 - v_b`).  Above the first `flip` the gaps are
`g = w^M` (`M` 4 × 3; a split replaces `M` by `M S`, column `l` plus column `s`), and a leaf box is checked by `checkBox`
with the matrix `M`.  Below a `flip` the old coordinates are three integer polynomials `x = X(w)` (`Xeval X w`), the gaps
`g = x^E` (`E` the matrix at the flip), and a leaf box is checked by `checkPBox`: the term written in `x`, divided by its
largest monomial of `x`, `x = X(w)` substituted, divided by its largest monomial of `w`, then the identity as for a box
(prodverify `_pbox_fast` with `PolyChart(X, (0, 1, 2), E)`).  `inReg lo hi w`: the open region `lo < w < hi`;
`SBox.leaves`, `SChart.leaves`: the boxes with an identity (a chart box with a plain identity, or the leaf boxes of its
tree).

```lean
-- one box of the polynomial chart x = X(w), gaps g = x^E
theorem ProdCert.checkPBox_sound (order : List ℕ) (E : Array (Array ℕ)) (X : Array UPoly) (bx : Box)
    (h : checkPBox order E X bx = true) (q : ℕ → ℝ) (y : Fin 3 → ℝ) (hy : ∀ j, 0 < y j ∧ y j < 1)
    (hX : ∀ j, 0 < Xeval X (boxX bx y) j) :
    ¬ ∀ e ∈ bx.entries, TermPos (bx.term e) (termR order I4 (chartU E (Xeval X (boxX bx y))) q (bx.term e))

-- a tree on the region [lo, hi] of a monomial chart (gaps w^M): no open set W of points w at which all terms of all
-- leaves are positive meets the open region (checkPNode_sound: the same below a flip, gaps X(w)^E, X(w) > 0 on W)
theorem ProdCert.checkMNode_sound (order : List ℕ) (q : ℕ → ℝ) :
    ∀ (nd : SNode) (M : Array (Array ℕ)) (lo hi : Array (ℤ × ℤ)), checkMNode order nd M lo hi = true →
    ∀ W : Set (Fin 3 → ℝ), IsOpen W → (∀ w ∈ W, BoxesPos order q nd.leaves (chartU M w)) → ∀ w ∈ W, ¬ inReg lo hi w

-- a case by charts whose boxes may carry trees: the statement of checkBCase_open, over all boxes with an identity
theorem ProdCert.checkSCase_open (cs : SCase) (h : checkSCase cs = true) (q : ℕ → ℝ) (U : Set (Fin 4 → ℝ))
    (hU : IsOpen U) (hpos : ∀ g ∈ U, ∀ t, 0 < g t) (hscale : ∀ g ∈ U, ∀ s : ℝ, 0 < s → (fun t => s * g t) ∈ U)
    (hterms : ∀ g ∈ U, ∀ ch ∈ cs.charts, ∀ bx ∈ ch.leaves, ∀ e ∈ bx.entries,
      TermPos (bx.term e) (termR cs.order I4 g q (bx.term e))) : U = ∅

theorem ProdCert.checkSStr_sound (s : String) (h : checkSStr s = true) : ∃ c, sparse s = some c ∧ SCertRefuted c
-- one chart box (test format, a record of the box prover)
theorem ProdCert.checkSTreeStr_sound (s : String) (h : checkSTreeStr s = true) :
    ∃ tr, stparse s = some tr ∧ ∃ E, chartE tr.par = some E ∧ SBoxRefuted tr.order E tr.box
```

The argument for a tree: an open set `W` of points at which all leaf terms are positive, and `w ∈ W` in the open region.
A `split` moves `w` (inside `W` and the region) so that `w_a ≠ w_b`; if `w_s < w_l`, the point `v` with `v_s = w_s / w_l`
lies in the open region of child `s` and is mapped to `w`.  A `cut` moves `w` off the cut plane.  A `flip` maps the open
region onto the reflected one.  At the leaves the closed boxes cover the region, `w` is moved into an open box inside `W`,
and the identity of that box excludes it.  At the chart level the point of the chart is moved into the open chart box as
for `checkBCase_open`.

For every certificate, the generated module proves by `native_decide`

```lean
theorem ProdCert.Data.check<id>  : ProdCert.checkStr data<id> = true            -- C<id>.lean, cases by cones
theorem ProdCert.Data.summary<id> : ProdCert.summaryStr data<id> = [id, parts, cases, cases by cones, cones, entries]
theorem ProdCert.Data.bcheck<id> : ProdCert.checkBStr bdata<id> = true          -- B<id>.lean, cases by charts
theorem ProdCert.Data.bsummary<id> : ProdCert.bsummaryStr bdata<id> = [id, parts, chart cases, checked, charts, boxes, entries]
theorem ProdCert.Data.scheck<id> : ProdCert.checkSStr sdata<id> = true          -- S<id>.lean, cases by charts with trees
theorem ProdCert.Data.ssummary<id> : ProdCert.ssummaryStr sdata<id> =
  [id, parts, chart cases, checked, charts, chart boxes, chart boxes with a tree, tree nodes, boxes with an identity, entries]
```

and `Data/All.lean` states `refuted<id> : ∃ c, parse data<id> = some c ∧ CertRefuted c`,
`brefuted<id> : ∃ c, bparse bdata<id> = some c ∧ BCertRefuted c` and
`srefuted<id> : ∃ c, sparse sdata<id> = some c ∧ SCertRefuted c`.  A case by charts is in `B<id>` with status 1 when
all its boxes have plain identities, and in `S<id>` with status 1 when some box has a tree and every certificate of the
case is supported; `SCaseRefuted` has the form of `BCaseRefuted` (the open-set statement over all boxes with an identity).  The summaries (counts computed by the exporter,
read back by the Lean parser) guard against parser/exporter mismatches.

What the checker verifies, case by case, is what prodverify.py verifies about the certificate itself: the exact
polynomial identity of every cone (`Σ c u^μ term = 0` in `(q, u)`) and of every box (`Σ c y^β (1-y)^(k-β) G_term = 0`
in `(q, y)`), positive weights, `0 ≤ β ≤ k`, at least one strictly positive term; for cones, that the cones are the
leaves of a bisection tree of the chamber (each split re-derived as in `subdiv.split`); for charts, that the charts are
rooted trees covering the 24 orders of the gaps (`charts_cover`), that the boxes of each chart cover the unit cube
(grid-cell check, implied by prodverify's tiling check), and that the chart exponents telescope; for trees, the
conditions of every node (`split`: two distinct axes, `lo_a = lo_b = 0`, `hi_a = hi_b`; `cut`: strictly inside;
`flip`: `hi_b ≤ 1` and the region in `[0, ∞)³`, also checked at every node below it as in `flip_refute`), that the leaf boxes
cover their region (the same grid check, implied by `tiles_region`), and the identity of every leaf box in its chart.

## What is still trusted (checked by Python only, or by hand)

* **The case enumeration** (`chi.cases` in `verify_part`): that the cases listed in the file are all the cases of the
  relabelled arrangement, and the **key logic across gauges** (`verify`: every key of the first gauge refuted in some
  gauge).  Lean checks each listed case, not that the list is complete.
* **Validity of the terms** as constraints of the case: that every term is a product of two valid rows `s Q(X_a,X_b)`
  of the case, a `D` term of a crossing pair or two inside points, an `N` term of a non-crossing pair, a nappe term of an
  arc row, or a signature/square term (`Terms.get`, `valid_rows`, `arc_rows`, rows from `pcert.describe`), hence
  positive at every realization of the case.  Lean treats the terms as given and proves that they cannot all be positive.
* **The geometric reduction**: a drawing of the arrangement gives a realization (sphere quadric `q`, sixth plane
  `H5 = G5(order) g`, `g > 0`) in one of the cases; for a fixed `q` the gap vectors of the realizations of a case form an
  open set, closed under positive scaling, at which all valid terms are positive (`R`, `S` non-negative).  These are the
  hypotheses of `CaseRefuted` / `checkBCase_open`.
* **The exporter** `lean/tools/export_cert_lean.py` (a transcription JSON → tokens; the term table of a cone/box is
  re-indexed, rationals `n/d` are kept as given; trees are written in prefix order).  The Lean summaries re-count parts,
  cases, cones, boxes, tree nodes and entries.
* Lean's compiler and `native_decide`, as in the rest of this project (in Lean 4.34 every use adds its own axiom,
  `<theorem>._native.native_decide.ax_1_1`, recording the result of the compiled evaluation), and the C compiler of the
  toolchain for the precompiled `ProdCheck` library.

Not supported: cubic terms `['C', row, term]` (they occur in 100854, which is not exported at all), boxes with a slack / frame / lift certificate (single cases of 442903, 442904, 442909, 324806 and 112372), and
trees with polynomial charts (2 of the 8 cases of 426822). So 166 of the 173 certificates are checked completely, and 6 of the other 7 in part.

## Repeat it

```sh
cd lean ; lake exe cache get ; lake build CircleCount.ProdCert.Sound CircleCount.ProdCert.SoundBox CircleCount.ProdCert.SoundSplit ; cd ..
bash lean/tools/lean_certs.sh 207192 107588 323005        # single certificates (one minute)
bash lean/tools/lean_certs.sh all                         # all of them: several hours, about 35 GB of disk space
```

A data module needs about 670 MB of memory plus about 5 bytes per byte of data. The larger ones have 180 MB of data and take about two minutes each.

## Results

All 173 certificates were exported between 15 and 24 December 2026, with Lean 4.34.1 and Mathlib v4.34.1. 166 are checked completely: all except 442903 (5 of 6 cases), 442904 (4 of 6), 442909 (2 of 4), 324806 (4 of 6),
112372 (2 of 4), 426822 (6 of 8) and 100854 (none). No case was refused. The checker for trees was tested with 30 damaged certificates (a coefficient, a sign, an exponent, a missing child, exchanged axes, regions with a gap); all were refused.

Printed axioms: `propext`, `Classical.choice`, `Quot.sound` for the soundness theorems; each data module adds the axiom of its own `native_decide`.
