# Product-relaxation certificates checked in Lean

The non-drawability certificates `certs/prod/<id>.json.gz` (format and semantics: `src/work_qlp/prodverify.py`) are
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
| `src/export_cert_lean.py` | streaming exporter JSON → integer-token string literal (and the index); `--trees` for the tree data |
| `src/lean_certs.sh` | regenerate all data and check every module, one Lean process at a time |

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
* **The exporter** `src/export_cert_lean.py` (a transcription JSON → tokens; the term table of a cone/box is
  re-indexed, rationals `n/d` are kept as given; trees are written in prefix order).  The Lean summaries re-count parts,
  cases, cones, boxes, tree nodes and entries.
* Lean's compiler and `native_decide`, as in the rest of this project (in Lean 4.34 every use adds its own axiom,
  `<theorem>._native.native_decide.ax_1_1`, recording the result of the compiled evaluation), and the C compiler of the
  toolchain for the precompiled `ProdCheck` library.

Not supported (cases left unchecked, reported in the table): cubic terms `['C', row, term]` (they occur in 100854,
which is therefore not exported at all) and boxes with a PSD slack / frame / lift certificate (1 case of 442903, 2 of 442904, 2 of 442909, 2 of 324806,
2 of 112372).  Boxes whose certificate is a tree (`{'tree': ...}`) have status 2 in `B<id>`; their cases are exported to
`S<id>` and checked there when the trees use only `split`, `cut`, `flip` and `boxes` with plain identities (2 cases each of
107588, 289440, 324806, 112372, 544684, 110947, 84737, 206592, 324190, 107228, 107371, 84410, 112346 and 89068, all 4 cases of 90430 and 108597,
4 of the 6 cases of 206468, and 4 of the 12 cases of 97310).  Still unchecked (status 2 in `S<id>` as well): trees with the divisor splits `hsplit`
(terms `['H', h, sigma, p, term]`) or the polynomial charts `pchart` of `prodverify.pchart_refute` (2 of the 8 cases of 426822),
and the sector / corner-split certificates of chart boxes.  The box
data of the four largest files (93296, 323978, 332091, 333958: above 200 MB) is split into one module per case.

## Regenerate and rebuild

```sh
cd src
bash lean_certs.sh            # export all certificates, check every module one at a time, log to Data/build.log
# or by hand:
python3 export_cert_lean.py ../lean/CircleCount/ProdCert/Data 207192 228357          # cases by cones -> C<id>.lean
python3 export_cert_lean.py --boxes ../lean/CircleCount/ProdCert/Data 200 323005      # cases by charts -> B<id>.lean
python3 export_cert_lean.py --boxes-split ../lean/CircleCount/ProdCert/Data 200 93296 # one module per case -> B<id>_<n>.lean
python3 export_cert_lean.py --trees ../lean/CircleCount/ProdCert/Data 200 107588      # cases with trees -> S<id>.lean (--trees-split: per case)
python3 export_cert_lean.py --index ../lean/CircleCount/ProdCert/Data                # All.lean
cd ../lean && lake build CircleCount.ProdCert.Data.C207192 CircleCount.ProdCert.Data.B323005 CircleCount.ProdCert.Data.S107588
```

Build modules one at a time on a loaded machine (`lake build CircleCount.ProdCert.Data.All` builds them in parallel).
A data module needs about 670 MB of memory plus about 5 bytes per byte of data (1.6 GB for 183 MB), and its `.olean`
and `.c` are each about as large as the data (about 17 GB in all for the 5.8 GB of data).

## Results and timings

Checked on 15 December 2026 (Lean 4.34.1, Mathlib v4.34.1; a machine with 12 cores at load about 30, all Lean runs
with `nice -n 15`, one or two at a time):

* **119 of the 122 certificate files in `certs/prod` are checked completely: 495 of their 500 cases.**  The five
  cases left are those with PSD/frame box certificates (442903: 1 case, 442904: 2, 442909: 2); every other case
  of these three files is checked.
* Later on 15 December, the certificates proved that day were added with `src/lean_new.sh`: 71000 (charts only,
  `B71000` 80 s), 81973 (`C81973` 8 s, `B81973` 101 s), 84473 (`C84473` 6 s, `B84473` 65 s), all complete, and
  `Data/All.lean` rebuilt.  So **122 of 125** files are checked completely.
* 23 December, with the checker for trees (`ProdCheck/Split.lean`): **166 of 173** files are checked completely.  Not
  complete: 442903 (5 of 6 cases), 442904 (4 of 6), 442909 (2 of 4), 324806 (4 of 6) and 112372 (2 of 4), whose other
  cases have slack certificates; 426822 (6 of 8; the trees of the other two contain polynomial charts); 100854 (cubic
  terms, not exported).  `python3 germ/leancount.py` (from `src/`) counts this again from the generated modules.
* 75 files have cases by cones, 254 cases (180 in 52 files certified by cones only, 74 in 23 mixed files;
  every such case has the single cone `M = I4`): 75 modules `C<id>`, 27 MB of data, 0.3 to 2.1 s each
  (Lake's time for the module: parsing the literal, elaboration, both `native_decide` runs), 45 s in all,
  670 MB of memory each.
* 70 files have cases by charts, 246 cases (241 with plain box identities): 108 modules `B<id>` /
  `B<id>_<n>` (the four largest files split by case), 5.8 GB of data, 1 s (1 MB) to 147 s (183 MB),
  71 minutes in all; memory 670 MB plus about 5 bytes per byte of data (1.6 GB for 183 MB).
* `Data/All.lean` (all 183 corollaries) builds in 6 s with 1.95 GB of memory.
* No discrepancy with prodverify.py: every exported certificate is accepted by the Lean checker, and the
  polynomials compared with prodverify's own functions are identical (above).
* The per-module theorems depend on `propext`, `Classical.choice`, `Quot.sound` and the module's own
  `native_decide` axiom (`<name>._native.native_decide.ax_1_1`: the compiled evaluation of the check).

**Cases with trees** (22 December; `ProdCheck/Split.lean`, `SoundSplit.lean`; Lean 4.34.1, load about 60 on 12 cores,
`nice -n 15`, one or two Lean processes at a time).  `S<id>` holds the cases whose chart boxes carry trees; the other
cases by charts of these files are in `B<id>` (plain identities) or unchecked (PSD).  In the first four files each tree is a
`split [0, 2]` (or `[2, 0]`) of the whole cube of chart 2 or 11 with one box `[0, 1]³` per child.  544684 has trees `flip 1`, `split`, `boxes` for
charts 7 and 12 (one and four, one and one boxes) and their mirror images.  90430 has one `split` per case, with one box per child for one key and five and one for the other.
110947, 84737 and 206592 have one `split` in two of their cases, with one box per child (110947: one and ten).  206468 has a `split` with three and one boxes in two
cases and trees `flip`, `split`, `boxes` (one and one, one and three boxes) in two others; 324190 has `flip`, `split`, `boxes` with three and five boxes in two of its
ten cases.  The other cases of these files are in `B<id>`; two of the eight cases of 84737 have cones (`C84737`, 7 s).  544092 and 85009 consist of whole cubes only
(`B544092` 39 s, `B85009` 25 s).  107228 and 112346 have one `split` in two of their six cases (two and one boxes), 107371 in two of its four (one box per child),
97310 in four of its twelve (one and one, three and one boxes; two more cases have cones, `C97310` 4 s).  84410 has `flip`, `split`, `boxes` with one box per child in two
of its four cases, 108597 in all four (two and one, three and one boxes).  90190, 431096 and 414184 have whole cubes only (`B90190` 59 s, `B431096` 81 s, `B414184` 103 s;
two cases of 414184 have cones, `C414184` 8 s).  89068 has one `split` with one box per child in two of its eight cases (`B89068` 70 s).
86914 has whole cubes only (`B86914` 107 s; two of its eight cases have cones, `C86914` 4 s).
84462 has trees in two of its eight cases (`S84462` 45 s); four more are whole cubes (`B84462` 62 s) and two have cones (`C84462` 3 s).
333953 has trees in two of its six cases (`S333953` 46 s); the other four are whole cubes (`B333953` 84 s).  93730 has whole cubes only (`B93730` 112 s).
112073 has whole cubes only (`B112073` 168 s; two of its ten cases have cones, `C112073` 11 s).
73341 has whole cubes only (`B73341` 147 s, twelve cases).
103760 has trees in two of its sixteen cases (`S103760` 24 s); the other fourteen are in one module per case (`B103760_<case>`, 239 s together).
84370 has whole cubes only, in one module per case (`B84370_<case>`, twenty cases, about 440 s together).
84124 has whole cubes only (`B84124` 50 s; two of its eight cases have cones, `C84124` 1 s).

| id | cases | by charts in B | in S | unchecked | entries in S | data MB (S) | time S (s) | max RSS (MB) | complete |
|---|---|---|---|---|---|---|---|---|---|
| 107588 | 4 | 2 | 2 | 0 | 984578 | 30.4 | 42 | 671 | yes |
| 289440 | 4 | 2 | 2 | 0 | 852636 | 26.9 | 33 | 728 | yes |
| 324806 | 6 | 2 | 2 | 2 (PSD) | 549068 | 39.2 | 37 | 686 | no |
| 112372 | 4 | 0 | 2 | 2 (PSD) | 572846 | 86.5 | 60 | 759 | no |
| 544684 | 2 | 0 | 2 | 0 | 1330110 | 52.4 | 67 | | yes |
| 90430 | 4 | 0 | 4 | 0 | 1543562 | 73.4 | 69 | | yes |
| 110947 | 4 | 2 | 2 | 0 | 1843384 | 64.0 | 100 | | yes |
| 84737 | 8 | 4 | 2 | 0 | 823116 | 25.4 | 30 | | yes |
| 206592 | 4 | 2 | 2 | 0 | 940742 | 29.3 | 43 | | yes |
| 206468 | 6 | 2 | 4 | 0 | 1824998 | 63.2 | 85 | | yes |
| 324190 | 10 | 8 | 2 | 0 | 1121678 | 45.8 | 82 | | yes |
| 107228 | 6 | 4 | 2 | 0 | 775612 | 24.6 | 34 | | yes |
| 97310 | 12 | 6 | 4 | 0 | 1838684 | 58.0 | 65 | | yes |
| 107371 | 4 | 2 | 2 | 0 | 1128738 | 34.4 | 54 | | yes |
| 84410 | 4 | 2 | 2 | 0 | 577450 | 33.2 | 30 | | yes |
| 112346 | 6 | 4 | 2 | 0 | 896790 | 28.1 | 39 | | yes |
| 108597 | 4 | 0 | 4 | 0 | 2630798 | 84.0 | 123 | | yes |
| 89068 | 8 | 6 | 2 | 0 | 501856 | 16.2 | 22 | | yes |
| 84462 | 8 | 4 | 2 | 0 | 1260736 | 39.1 | 45 | | yes |
| 333953 | 6 | 4 | 2 | 0 | 914072 | 28.6 | 46 | | yes |
| 103760 | 16 | 14 | 2 | 0 | 867436 | 38.5 | 24 | | yes |

`flip` (used by the stored certificate 544684).  Tests made before that file existed: the record of tree 12, case 0 of 544684 key 0 in gauge 3
(`src/explore/fresh/sym/rec/544684_0_3.jsonl`: flip 1, split [0, 1], two boxes of 48242 and 48254 entries) and its mirror
image (case 1, tree 1) are accepted by `checkSTreeStr` (5 s each).  Negative tests (each a theorem `checkSTreeStr s = false`
or `checkSStr s = false` by `native_decide`): on the split box of 107588 (case 2, chart 11) one coefficient + 1, one
coefficient negated, one β changed, one k changed, β > k, last entry dropped, a missing child, split axes swapped,
children swapped, the first child's certificate used for both, a region with a gap (chart box `[0,1]×[0,2]×[0,1]`,
leaves `[0,1]³`), a leaf box shortened, a cut with an empty part, another chart, another chamber; on the flip record the
corresponding ones plus another axis reflected, a reflection of axis 5, the reflection left out, regions `[0,0,0]-[1/2,1,1]`
and `[0,0,0]-[2,2,1]`; on the whole data of `S107588` one coefficient + 1 and the split axes swapped: all refused.
`cut` (in the four files no tree has one): three nested cuts on `[1/2,1/2,0]-[3/4,7/8,1/2]` of chart 7 of 426822 (case 0),
assembled from four leaf boxes of its tree (55 and 3 × 28173 entries), are accepted; a cut value moved (a gap), a cut on
another axis, children swapped, one coefficient + 1, a missing child and a larger region are refused.
`#print axioms` of `checkSCase_open`, `checkSStr_sound`, `checkSTreeStr_sound`: `propext`, `Classical.choice`, `Quot.sound`
(as `checkBCase_open`, `checkBStr_sound`); `scheck<id>` adds its own `native_decide` axiom.

Columns: cases of the file (by cones / by charts), cases checked in Lean, entries of all certificates, size of the
Lean data, Lake's time for the module(s) of the cases by cones (C) and by charts (B), largest memory (RSS).

| id | cases | by cones | by charts | checked in Lean | complete | entries | data MB | time C (s) | time B (s) | max RSS (MB) | unchecked |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 65052 | 2 | 0 | 2 | 2 | yes | 112086 | 27.9 | 0.0 | 16.0 | 681 |  |
| 65085 | 4 | 0 | 4 | 4 | yes | 591014 | 84.3 | 0.0 | 60.0 | 948 |  |
| 65159 | 6 | 4 | 2 | 6 | yes | 211390 | 41.8 | 0.5 | 27.0 | 757 |  |
| 65296 | 4 | 0 | 4 | 4 | yes | 549706 | 124.7 | 0.0 | 76.0 | 1221 |  |
| 69316 | 2 | 0 | 2 | 2 | yes | 138296 | 26.2 | 0.0 | 17.0 | 718 |  |
| 69556 | 2 | 2 | 0 | 2 | yes | 675 | 0.0 | 0.4 | 0.0 | 671 |  |
| 69598 | 4 | 4 | 0 | 4 | yes | 2382 | 0.1 | 0.5 | 0.0 | 671 |  |
| 69620 | 4 | 0 | 4 | 4 | yes | 305440 | 39.0 | 0.0 | 30.0 | 746 |  |
| 70346 | 2 | 2 | 0 | 2 | yes | 778 | 0.0 | 0.4 | 0.0 | 672 |  |
| 75037 | 12 | 4 | 8 | 12 | yes | 2259323 | 182.6 | 0.6 | 147.0 | 1610 |  |
| 82098 | 4 | 4 | 0 | 4 | yes | 5786 | 0.6 | 0.6 | 0.0 | 672 |  |
| 82110 | 4 | 4 | 0 | 4 | yes | 5755 | 0.6 | 0.6 | 0.0 | 672 |  |
| 82852 | 2 | 2 | 0 | 2 | yes | 798 | 0.0 | 0.5 | 0.0 | 671 |  |
| 83844 | 4 | 0 | 4 | 4 | yes | 909640 | 99.0 | 0.0 | 69.0 | 1094 |  |
| 84214 | 8 | 6 | 2 | 8 | yes | 342377 | 35.4 | 0.8 | 36.0 | 704 |  |
| 84313 | 8 | 4 | 4 | 8 | yes | 1214116 | 82.2 | 0.8 | 87.0 | 1060 |  |
| 84779 | 8 | 6 | 2 | 8 | yes | 266276 | 42.9 | 0.8 | 32.0 | 697 |  |
| 85670 | 2 | 2 | 0 | 2 | yes | 1766 | 0.1 | 0.6 | 0.0 | 670 |  |
| 85927 | 2 | 2 | 0 | 2 | yes | 1757 | 0.1 | 0.4 | 0.0 | 671 |  |
| 86141 | 2 | 2 | 0 | 2 | yes | 2603 | 0.2 | 0.7 | 0.0 | 672 |  |
| 86290 | 2 | 2 | 0 | 2 | yes | 1766 | 0.1 | 0.5 | 0.0 | 672 |  |
| 86832 | 2 | 0 | 2 | 2 | yes | 422428 | 55.0 | 0.0 | 43.0 | 796 |  |
| 86979 | 8 | 8 | 0 | 8 | yes | 11626 | 1.5 | 1.1 | 0.0 | 674 |  |
| 87144 | 4 | 2 | 2 | 4 | yes | 253977 | 30.7 | 0.4 | 26.0 | 678 |  |
| 87218 | 2 | 0 | 2 | 2 | yes | 355593 | 33.0 | 0.0 | 32.0 | 709 |  |
| 90081 | 2 | 2 | 0 | 2 | yes | 794 | 0.0 | 0.5 | 0.0 | 671 |  |
| 91503 | 4 | 4 | 0 | 4 | yes | 5180 | 0.3 | 0.6 | 0.0 | 672 |  |
| 91532 | 4 | 4 | 0 | 4 | yes | 5878 | 0.6 | 0.6 | 0.0 | 672 |  |
| 92006 | 2 | 2 | 0 | 2 | yes | 795 | 0.0 | 0.5 | 0.0 | 671 |  |
| 92023 | 2 | 2 | 0 | 2 | yes | 999 | 0.0 | 0.3 | 0.0 | 671 |  |
| 92264 | 2 | 2 | 0 | 2 | yes | 1733 | 0.1 | 0.7 | 0.0 | 671 |  |
| 92389 | 2 | 2 | 0 | 2 | yes | 1120 | 0.1 | 0.4 | 0.0 | 671 |  |
| 93296 | 10 | 0 | 10 | 10 | yes | 1875620 | 384.7 | 0.0 | 230.0 (10 modules) | 839 |  |
| 107148 | 4 | 0 | 4 | 4 | yes | 406600 | 38.2 | 0.0 | 40.0 | 690 |  |
| 107217 | 2 | 2 | 0 | 2 | yes | 2544 | 0.2 | 0.6 | 0.0 | 671 |  |
| 107398 | 2 | 2 | 0 | 2 | yes | 2533 | 0.2 | 0.5 | 0.0 | 671 |  |
| 107513 | 6 | 2 | 4 | 6 | yes | 1304519 | 80.8 | 0.5 | 97.0 | 1112 |  |
| 109165 | 4 | 0 | 4 | 4 | yes | 693296 | 140.8 | 0.0 | 86.0 | 1221 |  |
| 110933 | 4 | 4 | 0 | 4 | yes | 6123 | 0.7 | 0.7 | 0.0 | 673 |  |
| 111423 | 2 | 2 | 0 | 2 | yes | 2598 | 0.2 | 0.6 | 0.0 | 671 |  |
| 111555 | 2 | 2 | 0 | 2 | yes | 2309 | 0.1 | 0.6 | 0.0 | 671 |  |
| 112078 | 10 | 10 | 0 | 10 | yes | 16108 | 2.1 | 1.4 | 0.0 | 668 |  |
| 112834 | 6 | 2 | 4 | 6 | yes | 681337 | 167.4 | 0.5 | 104.0 | 1374 |  |
| 113562 | 2 | 2 | 0 | 2 | yes | 805 | 0.0 | 0.5 | 0.0 | 671 |  |
| 113695 | 6 | 2 | 4 | 6 | yes | 510908 | 122.3 | 0.4 | 80.0 | 1058 |  |
| 113732 | 20 | 16 | 4 | 20 | yes | 1167553 | 93.1 | 1.5 | 93.0 | 1134 |  |
| 113748 | 6 | 2 | 4 | 6 | yes | 760460 | 143.7 | 0.6 | 91.0 | 1162 |  |
| 114567 | 4 | 2 | 2 | 4 | yes | 248269 | 50.9 | 0.4 | 32.0 | 744 |  |
| 114568 | 4 | 2 | 2 | 4 | yes | 213648 | 39.1 | 0.3 | 26.0 | 877 |  |
| 114570 | 4 | 2 | 2 | 4 | yes | 125494 | 13.3 | 0.5 | 9.9 | 696 |  |
| 169138 | 6 | 0 | 6 | 6 | yes | 1021346 | 182.9 | 0.0 | 111.0 | 1511 |  |
| 169140 | 6 | 0 | 6 | 6 | yes | 942482 | 107.1 | 0.0 | 89.0 | 1165 |  |
| 185427 | 8 | 8 | 0 | 8 | yes | 7895 | 0.7 | 0.7 | 0.0 | 673 |  |
| 185429 | 4 | 2 | 2 | 4 | yes | 227741 | 21.9 | 0.5 | 18.0 | 711 |  |
| 185431 | 4 | 4 | 0 | 4 | yes | 3081 | 0.1 | 0.7 | 0.0 | 669 |  |
| 185456 | 8 | 8 | 0 | 8 | yes | 8144 | 0.8 | 0.9 | 0.0 | 673 |  |
| 185458 | 4 | 2 | 2 | 4 | yes | 225903 | 31.8 | 0.6 | 30.0 | 672 |  |
| 185460 | 4 | 4 | 0 | 4 | yes | 3435 | 0.2 | 0.4 | 0.0 | 672 |  |
| 206398 | 4 | 0 | 4 | 4 | yes | 196952 | 109.3 | 0.0 | 59.0 | 1121 |  |
| 206405 | 4 | 2 | 2 | 4 | yes | 150238 | 44.6 | 0.4 | 27.0 | 756 |  |
| 206987 | 8 | 8 | 0 | 8 | yes | 12187 | 1.4 | 1.1 | 0.0 | 674 |  |
| 207192 | 2 | 2 | 0 | 2 | yes | 690 | 0.0 | 0.5 | 0.0 | 671 |  |
| 207319 | 2 | 2 | 0 | 2 | yes | 722 | 0.0 | 0.4 | 0.0 | 671 |  |
| 209794 | 4 | 2 | 2 | 4 | yes | 688537 | 40.0 | 0.5 | 47.0 | 774 |  |
| 210218 | 4 | 0 | 4 | 4 | yes | 1042694 | 66.6 | 0.0 | 74.0 | 991 |  |
| 228258 | 2 | 2 | 0 | 2 | yes | 719 | 0.0 | 0.5 | 0.0 | 671 |  |
| 228357 | 2 | 2 | 0 | 2 | yes | 726 | 0.0 | 0.4 | 0.0 | 671 |  |
| 233435 | 6 | 6 | 0 | 6 | yes | 4932 | 0.4 | 0.5 | 0.0 | 673 |  |
| 251917 | 2 | 2 | 0 | 2 | yes | 1375 | 0.1 | 0.5 | 0.0 | 671 |  |
| 263141 | 2 | 0 | 2 | 2 | yes | 417059 | 29.8 | 0.0 | 37.0 | 684 |  |
| 290845 | 2 | 2 | 0 | 2 | yes | 2014 | 0.2 | 0.5 | 0.0 | 672 |  |
| 290846 | 2 | 0 | 2 | 2 | yes | 378623 | 21.8 | 0.0 | 27.0 | 712 |  |
| 291157 | 2 | 0 | 2 | 2 | yes | 252074 | 38.2 | 0.0 | 28.0 | 740 |  |
| 293048 | 2 | 0 | 2 | 2 | yes | 181872 | 18.4 | 0.0 | 15.0 | 706 |  |
| 313582 | 2 | 0 | 2 | 2 | yes | 113122 | 17.5 | 0.0 | 11.0 | 669 |  |
| 313964 | 2 | 0 | 2 | 2 | yes | 21991 | 8.3 | 0.0 | 4.4 | 686 |  |
| 314553 | 2 | 0 | 2 | 2 | yes | 164230 | 32.8 | 0.0 | 24.0 | 723 |  |
| 319328 | 2 | 0 | 2 | 2 | yes | 673780 | 36.0 | 0.0 | 49.0 | 757 |  |
| 319430 | 2 | 0 | 2 | 2 | yes | 320652 | 50.2 | 0.0 | 36.0 | 807 |  |
| 323005 | 2 | 0 | 2 | 2 | yes | 15175 | 1.3 | 0.0 | 1.2 | 673 |  |
| 323326 | 2 | 0 | 2 | 2 | yes | 388914 | 32.5 | 0.0 | 33.0 | 692 |  |
| 323706 | 2 | 0 | 2 | 2 | yes | 257348 | 27.3 | 0.0 | 23.0 | 701 |  |
| 323787 | 2 | 0 | 2 | 2 | yes | 434486 | 68.3 | 0.0 | 47.0 | 880 |  |
| 323978 | 10 | 0 | 10 | 10 | yes | 1490714 | 398.8 | 0.0 | 227.6 (10 modules) | 899 |  |
| 324020 | 18 | 18 | 0 | 18 | yes | 26725 | 4.4 | 2.1 | 0.0 | 678 |  |
| 324124 | 4 | 0 | 4 | 4 | yes | 835504 | 130.8 | 0.0 | 93.0 | 1344 |  |
| 324126 | 6 | 0 | 6 | 6 | yes | 1025691 | 101.8 | 0.0 | 92.0 | 935 |  |
| 324352 | 4 | 0 | 4 | 4 | yes | 701496 | 168.2 | 0.0 | 97.0 | 1326 |  |
| 329653 | 2 | 0 | 2 | 2 | yes | 15818 | 1.2 | 0.0 | 1.1 | 674 |  |
| 330231 | 2 | 0 | 2 | 2 | yes | 22849 | 2.9 | 0.0 | 2.2 | 668 |  |
| 330308 | 2 | 2 | 0 | 2 | yes | 1129 | 0.1 | 0.5 | 0.0 | 671 |  |
| 332091 | 10 | 0 | 10 | 10 | yes | 2385380 | 274.9 | 0.0 | 215.0 (10 modules) | 753 |  |
| 332924 | 2 | 0 | 2 | 2 | yes | 214653 | 80.7 | 0.0 | 41.0 | 1207 |  |
| 333915 | 4 | 2 | 2 | 4 | yes | 965293 | 71.4 | 0.5 | 76.0 | 1009 |  |
| 333958 | 12 | 0 | 12 | 12 | yes | 1982286 | 255.7 | 0.0 | 183.7 (12 modules) | 778 |  |
| 333959 | 6 | 0 | 6 | 6 | yes | 1337726 | 126.6 | 0.0 | 114.0 | 1117 |  |
| 334583 | 2 | 0 | 2 | 2 | yes | 116889 | 18.5 | 0.0 | 11.0 | 755 |  |
| 342328 | 8 | 2 | 6 | 8 | yes | 852512 | 158.6 | 0.7 | 99.0 | 1325 |  |
| 343869 | 8 | 2 | 6 | 8 | yes | 573086 | 99.7 | 0.7 | 52.0 | 1030 |  |
| 389031 | 2 | 2 | 0 | 2 | yes | 1985 | 0.1 | 0.6 | 0.0 | 671 |  |
| 416966 | 2 | 0 | 2 | 2 | yes | 277972 | 34.1 | 0.0 | 28.0 | 736 |  |
| 430107 | 4 | 0 | 4 | 4 | yes | 1127696 | 101.6 | 0.0 | 92.0 | 1161 |  |
| 430334 | 4 | 4 | 0 | 4 | yes | 2982 | 0.2 | 0.6 | 0.0 | 672 |  |
| 430336 | 4 | 4 | 0 | 4 | yes | 2664 | 0.2 | 0.5 | 0.0 | 672 |  |
| 431848 | 4 | 4 | 0 | 4 | yes | 6152 | 0.6 | 0.5 | 0.0 | 673 |  |
| 442903 | 6 | 2 | 4 | 5 | no | 1141299 | 94.9 | 0.6 | 90.0 | 1214 | PSD/frame boxes |
| 442904 | 6 | 2 | 4 | 4 | no | 738407 | 43.9 | 0.4 | 55.0 | 815 | PSD/frame boxes |
| 442909 | 4 | 0 | 4 | 2 | no | 322594 | 58.6 | 0.0 | 43.0 | 726 | PSD/frame boxes |
| 442917 | 4 | 0 | 4 | 4 | yes | 253569 | 109.8 | 0.0 | 63.0 | 965 |  |
| 445183 | 4 | 4 | 0 | 4 | yes | 6177 | 0.8 | 0.7 | 0.0 | 667 |  |
| 450475 | 2 | 2 | 0 | 2 | yes | 1230 | 0.1 | 0.6 | 0.0 | 671 |  |
| 450477 | 2 | 2 | 0 | 2 | yes | 995 | 0.0 | 0.4 | 0.0 | 671 |  |
| 451172 | 2 | 2 | 0 | 2 | yes | 2783 | 0.2 | 0.4 | 0.0 | 672 |  |
| 473563 | 2 | 0 | 2 | 2 | yes | 236448 | 55.1 | 0.0 | 35.0 | 728 |  |
| 556045 | 2 | 2 | 0 | 2 | yes | 735 | 0.0 | 0.4 | 0.0 | 671 |  |
| 556396 | 2 | 0 | 2 | 2 | yes | 279942 | 99.8 | 0.0 | 48.0 | 989 |  |
| 556407 | 2 | 0 | 2 | 2 | yes | 381478 | 58.6 | 0.0 | 44.0 | 808 |  |
| 557165 | 2 | 2 | 0 | 2 | yes | 1080 | 0.0 | 0.4 | 0.0 | 671 |  |
| 557166 | 2 | 0 | 2 | 2 | yes | 748582 | 59.8 | 0.0 | 58.0 | 835 |  |
| 557440 | 2 | 2 | 0 | 2 | yes | 722 | 0.0 | 0.6 | 0.0 | 671 |  |
| 557554 | 2 | 2 | 0 | 2 | yes | 2821 | 0.3 | 0.5 | 0.0 | 672 |  |
| 557600 | 2 | 2 | 0 | 2 | yes | 2824 | 0.2 | 0.6 | 0.0 | 672 |  |

122 certificate files, 119 with every case checked in Lean; 495 of 500 cases checked; 5791 MB of data; Lake time 45 s (cones) + 4238 s (charts).
