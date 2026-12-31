# Angle certificates for six circles, checked in Lean

7,842 of the 8,761 arrangements without a drawing can be excluded with the angles of triples of circles alone (paper, Section 7, Lemma 7.1 (a), (b)).  For each of them Lean checks the argument from the
table of regions of the arrangement to the conclusion "no six circles have this table":

```lean
theorem CircleCount.AngleCert.not_drawable_entries : ∀ e ∈ entries, ¬ Drawable6 e.table
theorem CircleCount.AngleCert.entries_length : entries.length = 7842
```

There is no `sorry` and no `native_decide`: the checker is run by the kernel of Lean (`decide +kernel`).  `#print axioms not_drawable_entries` gives `propext, Classical.choice, Quot.sound`.

"Six circles" always means an `Arrangement 6`: any two of the circles are disjoint or meet in exactly two points, and no point lies on three of them.  The 7,842 entries have 7,305 different tables: a table
does not determine the arrangement.

## 1. What is proved in Lean

### 1.1 The statement

The definitions that the final theorem uses (`Statement.lean`, `FiveCircles.lean`, `SixAngles.lean`):

```lean
abbrev Plane := EuclideanSpace ℝ (Fin 2)
structure Circle where
  centre : Plane
  radius : ℝ
  radius_pos : 0 < radius
def Circle.curve (C : Circle) : Set Plane := {p | dist p C.centre = C.radius}
def Circle.disc (C : Circle) : Set Plane := {p | dist p C.centre < C.radius}

/-- `n` circles; any two are disjoint or meet in exactly two points, and no point lies on three of them. -/
structure Arrangement (n : ℕ) where
  circle : Fin n → Circle
  cross : ∀ i j, i ≠ j → Disjoint (circle i).curve (circle j).curve ∨
    ∃ p q, p ≠ q ∧ (circle i).curve ∩ (circle j).curve = {p, q}
  simple : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (circle i).curve ∩ (circle j).curve ∩ (circle k).curve = ∅

/-- The regions of a drawing: for each point outside the curves, the set of the circles around it. -/
def Arrangement.regions {n : ℕ} (A : Arrangement n) : Set (Finset (Fin n)) :=
  {s | ∃ p, (∀ i, p ∉ (A.circle i).curve) ∧ ∀ i, i ∈ s ↔ p ∈ (A.circle i).disc}

abbrev Table6 := Finset (Finset (Fin 6))

/-- Some six circles have exactly the regions of `T`, after inside and outside were exchanged for the circles in `f`. -/
def Drawable6 (T : Table6) : Prop :=
  ∃ (A : Arrangement 6) (f : Finset (Fin 6)), ∀ s, s ∈ A.regions ↔ symmDiff s f ∈ T
```

`Drawable6` is `Drawable` of `FiveCircles.lean` with 6 in place of 5.  `DrawableN` is the same for `n` circles
(`drawable6_iff`, `drawable_iff`: both are `DrawableN`, by `Iff.rfl`).

In the data a table is a list of numbers; the number `s` is the region inside the circles `i` for which bit `i` of
`s` is set (`AngleCert/Sound.lean`):

```lean
def region (n s : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => s.testBit i.val = true
def table (n : ℕ) (regs : List ℕ) : TableN n := (regs.map (region n)).toFinset
structure Entry where        -- AngleCert/Checker.lean
  index : Nat                -- number of the arrangement in arrangements/arr_6.txt, counted from 0 (not used by Lean)
  regs : List Nat
  cert : Cert
def Entry.table (e : Entry) : Table6 := AngleCert.table 6 e.regs      -- AngleCert/Sound.lean
```

For example the first entry is the arrangement 1079 with `regs = [0, 1, 2, 3, 5, 7, 9, 13, 15, 21, 25, 29, 31, 37,
41, 45, 53]`, and `All.lean` also states its theorem with the table written as sets:

```lean
theorem not_drawable_1079 : ¬ Drawable6
    {∅, {0}, {1}, {0, 1}, {0, 2}, {0, 1, 2}, {0, 3}, {0, 2, 3}, {0, 1, 2, 3}, {0, 2, 4}, {0, 3, 4}, {0, 2, 3, 4},
     {0, 1, 2, 3, 4}, {0, 2, 5}, {0, 3, 5}, {0, 2, 3, 5}, {0, 2, 4, 5}}
```

### 1.2 Three circles with all eight kinds of regions (`Krupp.lean`, new)

`Angles.lean` had Lemma 7.1 (b): if one of the eight kinds of regions of three pairwise crossing circles is missing,
its three angles have a sum `< π` (`Circle.angle_sum`).  Lemma 7.1 (a) was not in Lean.  Now:

```lean
-- the analytic part: the cosines of a triangle on the sphere
theorem sum_gt_pi {a b c : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hc : c ^ 2 < 1)
    (hdet : 0 < 1 - a ^ 2 - b ^ 2 - c ^ 2 - 2 * a * b * c) : π < arccos a + arccos b + arccos c

-- a negative determinant means that a kind of region is missing (signs: 1 outside, -1 inside)
theorem Circle.missing_of_det_neg {C D E : Circle} (hCD : C.Crossing D) (hCE : C.Crossing E) (hDE : D.Crossing E)
    (hdet : C.det D E < 0) : ∃ s₁ s₂ s₃ : ℝ, s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧ s₃ ^ 2 = 1 ∧
      ∀ p, 0 < s₁ * C.pow p → 0 < s₂ * D.pow p → ¬ 0 < s₃ * E.pow p

theorem Circle.det_pos_of_regions {C D E : Circle} (hCD : C.Crossing D) (hCE : C.Crossing E) (hDE : D.Crossing E)
    (hno : ∀ p, C.pow p = 0 → D.pow p = 0 → E.pow p ≠ 0)
    (hall : ∀ s₁ s₂ s₃ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 → s₃ ^ 2 = 1 →
      ∃ p, 0 < s₁ * C.pow p ∧ 0 < s₂ * D.pow p ∧ 0 < s₃ * E.pow p) : 0 < C.det D E

theorem Circle.krupp_sum {C D E : Circle} (hCD : C.Crossing D) (hCE : C.Crossing E) (hDE : D.Crossing E)
    (hdet : 0 < C.det D E) {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    π < arccos (s₁ * s₂ * C.cosLens D) + arccos (s₁ * s₃ * C.cosLens E) + arccos (s₂ * s₃ * D.cosLens E)

-- together: the counterpart of Circle.angle_sum
theorem Circle.angle_sum_gt {C D E : Circle} (hCD : C.Crossing D) (hCE : C.Crossing E) (hDE : D.Crossing E)
    (hno : ∀ p, C.pow p = 0 → D.pow p = 0 → E.pow p ≠ 0)
    (hall : ∀ s₁ s₂ s₃ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 → s₃ ^ 2 = 1 →
      ∃ p, 0 < s₁ * C.pow p ∧ 0 < s₂ * D.pow p ∧ 0 < s₃ * E.pow p)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    π < arccos (s₁ * s₂ * C.cosLens D) + arccos (s₁ * s₃ * C.cosLens E) + arccos (s₂ * s₃ * D.cosLens E)
```

How `missing_of_det_neg` is proved (an algebraic route, no topology).  Let `A, B, Γ` be the cofactors of the first row
of the matrix of inner products of the three circles, `α = A + B + Γ` and
`L(p) = A·C.pow p + B·D.pow p + Γ·E.pow p`.  One polynomial identity (`polar_real`, checked with sympy before it was
given to Lean) says

    α · L(p) = |α p − (A c_C + B c_D + Γ c_E)|² − A · det.

`A > 0` because `D` and `E` cross, so for `det < 0` the number `α·L(p)` is positive at every point `p` (`polar_pos`).
At a crossing `a₁` of `D` and `E` only `α·A·C.pow a₁ > 0` is left, at a crossing `a₂` of `C` and `E` only
`α·B·D.pow a₂ > 0`, at a crossing `a₃` of `C` and `D` only `α·Γ·E.pow a₃ > 0`.  A point `p` on the other side of `C`
than `a₁`, of `D` than `a₂` and of `E` than `a₃` would make all three terms of `α·L(p)` negative.  So this kind of
region is missing.  `det = 0` would give a common point of the three circles (`Crossing.points`), which
`Arrangement.simple` excludes.  For `det > 0` the three cosines satisfy the condition of `sum_gt_pi`.

### 1.3 From a table to angles, for any number of circles (`SixAngles.lean`, new)

`TableN n`, `DrawableN`, `CrossN`, `MissingN`, `sideN` are `Table`, `Drawable`, `Cross`, `Missing`, `side` of
`FiveCircles.lean` with `Fin n` in place of `Fin 5`; `AllEightN T i j k` says that all eight kinds of regions of
`i, j, k` occur in `T`.  The theorem `angles` becomes

```lean
theorem anglesN {n : ℕ} {T : TableN n} (h : DrawableN T) : ∃ θ : Fin n → Fin n → ℝ,
    (∀ i j, θ i j = θ j i) ∧
    (∀ i j, i ≠ j → CrossN T i j → 0 < θ i j ∧ θ i j < π) ∧
    (∀ i j k m, i ≠ j → j ≠ k → i ≠ k → CrossN T i j → CrossN T i k → CrossN T j k →
      m ⊆ {i, j, k} → MissingN T i j k m →
      sideN m i j (θ i j) + sideN m i k (θ i k) + sideN m j k (θ j k) < π) ∧
    ∀ i j k m, i ≠ j → j ≠ k → i ≠ k → AllEightN T i j k →
      π < sideN m i j (θ i j) + sideN m i k (θ i k) + sideN m j k (θ j k)
```

The second and the third part are those of `angles`; the first (symmetry) and the last (all eight kinds, from
`Circle.angle_sum_gt`) are new.  `FiveCircles.lean` is unchanged and still compiles.

### 1.4 The checker and its soundness (`AngleCert/Checker.lean`, `AngleCert/Sound.lean`, new)

A certificate is a list of rows with natural numbers as multipliers (`Cert := List (Nat × Row)`):

| row | the checker computes from the table | inequality for every drawing |
|---|---|---|
| `N i j k a b c` | `i < j < k < n`; the pairs `ij`, `ik`, `jk` cross (all four kinds of regions occur); no region has the sides `a, b, c` of `i, j, k` (`true` = inside) | `sd a b θij + sd a c θik + sd b c θjk < π` |
| `K i j k a b c` | `i < j < k < n`; all eight kinds of regions of `i, j, k` occur (then the three pairs cross: `AllEightN.cross`) | `sd a b θij + sd a c θik + sd b c θjk > π` |
| `lo i j` | `i < j < n`; the pair crosses | `0 < θij` |
| `hi i j` | `i < j < n`; the pair crosses | `θij < π` |

Here `sd a b x` is `x` for `a = b` and `π − x` otherwise.  Nothing about a row is taken from the certificate except
which row is meant.  `checkAngle n regs c : Bool` tests that every row is valid for the table, adds up the rows with
their multipliers as a linear form with integer coefficients (constant times `π`, one coefficient for each pair), and
accepts if all coefficients of angles are zero, the constant is `≤ 0` and some multiplier is positive.  Then a positive
number would be `≤ 0`:

```lean
theorem checkAngle_sound (n : ℕ) (regs : List ℕ) (c : Cert) (h : checkAngle n regs c = true) :
    ¬ DrawableN (table n regs)
theorem checkAngle_sound6 (regs : List ℕ) (c : Cert) (h : checkAngle 6 regs c = true) : ¬ Drawable6 (table 6 regs)
theorem not_drawable_of_all {l : List Entry} (h : l.all Entry.check = true) : ∀ e ∈ l, ¬ Drawable6 e.table
-- the same with the table as a set of sets; the codes of the regions are computed from the sets
theorem checkTable_sound (T : Table6) (c : Cert) (h : checkTable T c = true) : ¬ Drawable6 T
```

`Checker.lean` contains only the program and does not import Mathlib; it uses natural numbers, integers, Booleans and
lists, and recursion on lists, so the kernel can evaluate it.  `Sound.lean` has the meaning of the rows over `ℝ` and
the proof.  Axioms of all four theorems: `propext, Classical.choice, Quot.sound`.

### 1.5 The data and the final theorems (`AngleCert/Data/P00.lean` … `P15.lean`, `AngleCert/All.lean`, generated)

The 16 data modules hold the 7,842 entries (500 per module, in pieces of 50) and import only `Checker.lean`.
For each piece the kernel evaluates the checker:

```lean
theorem p00_0_ok : p00_0.all Entry.check = true := by decide +kernel
```

`decide +kernel` gives a proof of the form `of_decide_eq_true (Eq.refl true)` to the kernel as an auxiliary lemma (in
this version of Lean the term is `of_decide_eq_true (id (Eq.refl true))`), and the kernel has to compute the left side
to accept it.  The compiler is not involved (`native_decide` is not used anywhere).  `All.lean` puts the pieces together:

```lean
def entries : List Entry := Data.p00 ++ Data.p01 ++ … ++ Data.p15
theorem entries_ok : entries.all Entry.check = true
theorem not_drawable_entries : ∀ e ∈ entries, ¬ Drawable6 e.table
theorem entries_length : entries.length = 7842
theorem entries_increasing : increasing (entries.map Entry.index) = true     -- no arrangement twice
theorem entries_without_K : (entries.filter fun e => !e.usesK).length = 6298  -- only rows N, lo, hi
theorem entries_with_K : (entries.filter Entry.usesK).length = 1544           -- at least one row K
theorem not_drawable_1079 : ¬ Drawable6 {∅, {0}, {1}, …}                      -- one entry written out
```

`#print axioms` (`lean/tools/axioms.lean`):

| theorem | axioms |
|---|---|
| `not_drawable_entries`, `not_drawable_1079`, `checkAngle_sound`, `checkAngle_sound6`, `checkTable_sound`, `not_drawable_of_all`, `anglesN`, `Circle.angle_sum_gt`, `Circle.det_pos_of_regions`, `Circle.missing_of_det_neg`, `Circle.krupp_sum`, `sum_gt_pi`, `polar_real` | `propext, Classical.choice, Quot.sound` |
| `entries_ok`, `Data.p00_ok` … `Data.p15_ok`, `entries_increasing`, `entries_without_K`, `entries_with_K` | `propext` |
| `entries_length` | none |

The certificates: 80,874 rows in all (44,003 `N`, 2,771 `K`, 14,935 `lo`, 19,165 `hi`), at most 16 rows per
certificate, multipliers from 1 to 12, tables with 16 to 32 regions.  6,298 certificates use only missing regions
and the bounds, so these exclusions rest on the angle lemma of `Angles.lean` alone; 1,544 need the new inequality of
`Krupp.lean`.  (The stored certificates of the independent check use a `K` row in 3,998 cases; for 2,454 of them the
linear program without `K` rows also has a certificate, and that one is used.  For the 1,544 no certificate without
`K` rows exists: the linear program without them is feasible, in floating point with a clear margin; this is a
statement of a program, `lp_nonly.py`, not of Lean.)

### 1.6 Tests inside Lean (`AngleCert/Test.lean`, new)

* The four tables of `FiveCircles.lean` as lists of numbers computed from the codes: `table 5 regs331 = table331`
  and the same for 356, 487, 648 (`decide`); the checker proves `¬ Drawable table331` etc. again, with the rows that
  the proofs in `FiveCircles.lean` use.
* What must be refused is refused (by `decide +kernel`).  As `checkAngle … = false`: a row left out, a bound left
  out, a multiplier changed, all multipliers zero, the empty certificate, a certificate of another table, a sum of
  valid rows that is no contradiction.  As `Row.valid … = false`: an `N` row for a region that occurs, a `K` row for
  three circles with a missing region, circles in the wrong order or out of range, a bound for circles that do not
  cross.
* `Drawable6` is not always false and `table` reads the numbers as intended: `table_concentric` (the list
  `[0, 32, 48, 56, 60, 62, 63]` is the table of six circles with a common centre), `drawable6_concentric` and
  `drawable6_concentric'` (this table is `Drawable6`), and hence `no_certificate_concentric`: the checker accepts no
  certificate at all for it.  In this example no two circles cross.
* `AngleCert/TestCrossing.lean` (written by the referee): the same for a drawing in which two circles cross, and with
  an exchange of sides.  Circles 0 and 1 of radius 5 with the centres (0, 0) and (6, 0), inside four circles with the
  centre (3, 0): `drawable_six` (`Drawable6` of the table `[0, 32, 48, 56, 60, 61, 62, 63]`), `cross_six` (the circles
  0 and 1 cross in the table, so the rows `lo 0 1`, `hi 0 1` are valid), `drawable_six_flipped` (the same drawing for
  the table with inside and outside of circle 5 exchanged, `f = {5}`), `no_certificate_six`.
  There is no example in Lean with three pairwise crossing circles.

## 2. What is still trusted

1. **That the table belongs to the arrangement.**  The table of an entry is computed outside Lean by
   `lean/tools/angle/tables.py` from the code in `arrangements/arr_6.txt`: curves are numbered in the order of their
   first darts, the faces of the map are found, and the side of each face with respect to each curve is counted from
   the face of dart 0.  Lean proves "no six circles have this table (up to exchange of sides)".  That a drawing of
   the arrangement with circles would have exactly this table up to exchange of sides, and that the program computes
   the table correctly, is not proved in Lean.  Section 3 has the tests.  As in `FiveCircles.lean`, the theorem is
   about tables, so it says a little more than needed: no arrangement of six circles at all has one of these tables.
2. **The reading of the statement**: the definitions in 1.1 (about 25 lines).
3. **Lean**: the kernel, and that Mathlib and the project were built by this Lean.  No compiler and no evaluation
   outside the kernel is trusted for these theorems.

Not trusted: the linear programs, the certificates, `ineq`, the scripts that convert and export, the Python copy of
the checker.  They only produce data; a wrong certificate would be refused by the kernel.  The exporter could at
worst pair a table with the wrong number of an arrangement; `lean/tools/check_data.py` compares what the Lean files hold
with a fresh computation.

## 3. Tests of the tables (by programs, outside Lean)

* **The tables in the Lean files are those of the arrangements.**  `python3 lean/tools/check_data.py` computes the 7,842 tables again from the codes, with a decoder written from the description of the code only, and compares.
  Result: no difference.
* **Real drawings** (28 December 2026).  For the drawings of all 600,662 drawable arrangements the table was read off the circles (sample points at every crossing, ball arithmetic) and compared with the table that `tables.py` computes
  from the code, under every isomorphism of the maps: no difference.
* **Pairs and triples.**  The crossing pairs and the triples with 8 and with 7 kinds of regions that follow from the tables are, for all 609,423 arrangements, those of the C++ program `check/second/tools/ineq.cpp`.
* **No clash.**  No drawable arrangement has the table of an entry, also not after a renumbering of the circles and an exchange of inside and outside.

## 4. Files

| file | content |
|---|---|
| `CircleCount/Krupp.lean` | Lemma 7.1 (a) for three circles |
| `CircleCount/SixAngles.lean` | tables, `Drawable6`, the angle theorem for any number of circles |
| `CircleCount/AngleCert/Checker.lean` | the checker (no Mathlib) |
| `CircleCount/AngleCert/Sound.lean` | its soundness |
| `CircleCount/AngleCert/Data/P00.lean` ... `P15.lean`, `All.lean` | generated: the 7,842 entries, and the final theorems |
| `CircleCount/AngleCert/Test.lean`, `TestCrossing.lean` | tests inside Lean |
| `tools/angle/` | how the data was made: `tables.py`, `lp_nonly.py`, `convert.py`, `export_lean.py` (in this order: `lp_nonly.py`; `convert.py`; `export_lean.py CircleCount/AngleCert/Data 500`) |

## 5. Repeat it

```sh
cd lean ; lake exe cache get
lake build CircleCount.AngleCert.All CircleCount.AngleCert.Test CircleCount.AngleCert.TestCrossing        # about 4 minutes, 6 GB of memory
lake env lean tools/axioms.lean
```

## 6. What is not covered

919 of the 8,761 undrawable arrangements have no certificate of this kind (`angle_proof` = `no` in `proofs/index.csv`).  For all
of them the linear program with the rows `K`, `N` and the bounds is feasible (floating point; every row can be satisfied with a
slack of at least π/60).  By the classes of the repository: flow 427,
prod 173, lorentz 114, qlp 66, tangent 65, keyflow 35, hyp 21, collapse 18.  Covered: all 4,652 of inherit, all 1,531
of angle, 1,657 of the 2,084 of flow, 2 of the 116 of lorentz.  Nothing was done in Lean for the 919, and the other
relations of Section 7 of the paper (quadruples of circles, turning tangents, chords, cross-ratios) are not in Lean.

Also not done: a proof in Lean that the table is the table of the arrangement (Section 2, point 1); this would need
the combinatorial maps and the Jordan curve theorem for arrangements of circles in Lean.

