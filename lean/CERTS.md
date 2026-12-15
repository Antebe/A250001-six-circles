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
| `CircleCount/ProdCert/Data/` | **generated, git-ignored**: `C<id>.lean` (cases by cones), `B<id>.lean` (cases by charts; `B<id>_<n>.lean`, one module per case, for the four largest files), `All.lean` (index + corollaries) |
| `src/export_cert_lean.py` | streaming exporter JSON → integer-token string literal (and the index) |
| `src/lean_certs.sh` | regenerate all data and check every module, one Lean process at a time |

`ProdCheck` is a separate Lake library with `precompileModules = true` (`lakefile.toml`): its code is compiled to a
shared library, so `native_decide` in the data modules runs the checker natively (certificate 324020: 1.9 s instead of
12.6 s in the IR interpreter).  It imports nothing beyond Lean core.  `CircleCount.lean` imports the two soundness modules; the data
modules are not part of the default build.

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

For every certificate, the generated module proves by `native_decide`

```lean
theorem ProdCert.Data.check<id>  : ProdCert.checkStr data<id> = true            -- C<id>.lean, cases by cones
theorem ProdCert.Data.summary<id> : ProdCert.summaryStr data<id> = [id, parts, cases, cases by cones, cones, entries]
theorem ProdCert.Data.bcheck<id> : ProdCert.checkBStr bdata<id> = true          -- B<id>.lean, cases by charts
theorem ProdCert.Data.bsummary<id> : ProdCert.bsummaryStr bdata<id> = [id, parts, chart cases, checked, charts, boxes, entries]
```

and `Data/All.lean` states `refuted<id> : ∃ c, parse data<id> = some c ∧ CertRefuted c` and
`brefuted<id> : ∃ c, bparse bdata<id> = some c ∧ BCertRefuted c`.  The summaries (counts computed by the exporter,
read back by the Lean parser) guard against parser/exporter mismatches.

What the checker verifies, case by case, is what prodverify.py verifies about the certificate itself: the exact
polynomial identity of every cone (`Σ c u^μ term = 0` in `(q, u)`) and of every box (`Σ c y^β (1-y)^(k-β) G_term = 0`
in `(q, y)`), positive weights, `0 ≤ β ≤ k`, at least one strictly positive term; for cones, that the cones are the
leaves of a bisection tree of the chamber (each split re-derived as in `subdiv.split`); for charts, that the charts are
rooted trees covering the 24 orders of the gaps (`charts_cover`), that the boxes of each chart cover the unit cube
(grid-cell check, implied by prodverify's tiling check), and that the chart exponents telescope.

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
  re-indexed, rationals `n/d` are kept as given).  The Lean summaries re-count parts, cases, cones, boxes and entries.
* Lean's compiler and `native_decide` (`Lean.ofReduceBool`), as in the rest of this project, and the C compiler of the
  toolchain for the precompiled `ProdCheck` library.

Not supported (cases left unchecked, reported in the table): cubic terms `['C', row, term]` (none occur in the stored
certificates) and boxes with a PSD slack / frame / lift certificate (1 case of 442903, 2 of 442904, 2 of 442909).  The box
data of the four largest files (93296, 323978, 332091, 333958: above 200 MB) is split into one module per case.

## Regenerate and rebuild

```sh
cd src
bash lean_certs.sh            # export all certificates, check every module one at a time, log to Data/build.log
# or by hand:
python3 export_cert_lean.py ../lean/CircleCount/ProdCert/Data 207192 228357          # cases by cones -> C<id>.lean
python3 export_cert_lean.py --boxes ../lean/CircleCount/ProdCert/Data 200 323005      # cases by charts -> B<id>.lean
python3 export_cert_lean.py --index ../lean/CircleCount/ProdCert/Data                # All.lean
cd ../lean && lake build CircleCount.ProdCert.Data.C207192 CircleCount.ProdCert.Data.B323005
```

Build modules one at a time on a loaded machine (`lake build CircleCount.ProdCert.Data.All` builds them in parallel).
A data module needs about 670 MB of memory plus about 4 bytes per byte of data (915 MB for 60 MB of data), and its
`.olean` and `.c` are each about as large as the data.

## Results and timings

TIMINGS
