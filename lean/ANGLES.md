# Angle certificates for six circles, checked in Lean

Of the 8,761 arrangements of six pseudocircles that the project lists as not drawable with circles
(`data/excl_upper.txt`), 7,842 can be excluded with the angles of triples of circles alone (paper, Section 7
"Exclusion II: angles", Lemma 7.1 (a), (b)).  For each of these 7,842 the argument is now checked by Lean from the
table of regions of the arrangement to the conclusion "no six circles have this table":

```lean
theorem CircleCount.AngleCert.not_drawable_entries : ∀ e ∈ entries, ¬ Drawable6 e.table
theorem CircleCount.AngleCert.entries_length : entries.length = 7842
```

There is no `sorry` and no `native_decide`: the checker is run by the kernel of Lean (`decide +kernel`).
`#print axioms not_drawable_entries` gives `propext, Classical.choice, Quot.sound`.

"Six circles" always means an `Arrangement 6`: any two of the circles are disjoint or meet in exactly two points, and
no point lies on three of them.  The 7,842 entries are 7,842 arrangements but only 7,305 different tables: a table
does not determine the arrangement (the 609,423 codes of `arr_6.txt` have 529,321 different tables), and 489 tables
of the list belong to 2 to 5 entries each, always with the same certificate.

State: 28 December 2026, Lean 4.34.1, Mathlib v4.34.1.  The Lean sources are new files in `lean/CircleCount/`; no
existing file of the repository was changed.  The programs outside Lean, the logs and the intermediate data are in the
folder `lean-angle-work/` next to the repository (its `NOTES.md` is the log of the work, `PROPOSED_CHANGES.md` lists
changes to existing files that were not made).

Note for readers of the repository: `lean-angle-work/scripts/` in this file is the folder `lean/angle-tools/` of the repository, and
`independent-check/` is `independent/independent-check/`.  The logs, the intermediate data and the files of the referee
(`lean-angle-work/logs/`, `data/`, `scratch/`) are not in the repository; they are not needed to check the theorems
(`lake build CircleCount.AngleCert.All`).  The root file `CircleCount.lean` imports the new modules except the data modules.

Three kinds of statements occur below, and they are kept apart: **proved in Lean**, **checked by a program**, and
**trusted / not done**.  The work was read by a referee (a separate session that got the files, not the conclusions);
what it found and what was changed is in Section 8.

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
  index : Nat                -- number of the arrangement in data/arr_6.txt, counted from 0 (not used by Lean)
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

`#print axioms` (file `lean-angle-work/logs/axioms.log`, made by `scripts/axioms.lean`):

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
   `lean-angle-work/scripts/tables.py` from the code in `data/arr_6.txt`: curves are numbered in the order of their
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
worst pair a table with the wrong number of an arrangement; `readback.py` (Section 3) compares what Lean holds with a
fresh computation.

## 3. Tests of the tables (checked by programs, outside Lean)

All scripts are in `lean-angle-work/scripts/`, logs in `lean-angle-work/logs/`.

What these tests can show and what not.  None of the 7,842 arrangements of the list has a drawing, so their tables
cannot be compared with drawings; test (b) compares the tables of all the *other* arrangements with their drawings and
so tests the program, not the entries.  `tables.py` was written after `amap.h` and `ops.h` of the independent check
(same method: faces of the map, sides counted across the edges), so the tests (c) and (e) show that two programs with
the same method agree, not two methods; the table program with a different method is that of the referee, test (f).

**(a) Five circles** (`test_a.py`).  For the codes 331, 356, 487, 648 of `data/arr_5.txt` the program gives exactly
the four tables of `FiveCircles.lean`, with the same numbering of the circles and without any exchange of sides
(equality of the sets of regions; besides the identity there are 1, 7, 3, 3 more renumberings with an exchange of
sides that map the table to itself).  In Lean: `Test.table331_eq` etc.

**(b) Drawings** (`test_b.py 1 0 2`, and `test_b.py 1 0 2 data/test_b_others.txt others`).  For every drawing of
`data/wit_6.txt` (596,982 lines, one for each of 596,982 arrangements; the doubles are taken exactly) and of the 56
other files of drawings (`wit_6_*.txt`, `witint_6.txt`: 4,702 lines for 3,812 arrangements, 3,680 of them not in
`wit_6.txt`; the integers of `witint_6.txt` and the 21-digit numbers of `wit_6_fibre.ld.txt` are taken exactly):

* the table of the drawing is computed by sampling: at each crossing of two circles four points are taken, one in
  each of the four corners, and ball arithmetic (python-flint `arb`) certifies that they lie on the four different
  sides of the two circles and that each is closer to the crossing than every other circle; every face has a corner,
  so every face is sampled (in `wit_6.txt`: 63,431,608 certified points, 17,051,866 faces, 13,885,776 names of regions);
* the numbering: the cyclic sequences of the crossings on the circles (`independent-check/geom.py`, ball arithmetic)
  give the map of the drawing with the circles numbered as in the file; **all** isomorphisms from the map of the code
  to this map are computed (also those that reverse the orientation), each gives a bijection between the curves of
  the code and the circles of the drawing;
* for every isomorphism the table of the drawing, renumbered, must be the table of the code after an exchange of
  sides.

Result: **all 596,982 drawings of `wit_6.txt` agree, and 4,699 of the 4,702 other drawings**; together these are
drawings of 600,662 arrangements, which are exactly the arrangements of `arr_6.txt` outside the list of 8,761.  (In
`wit_6.txt` 579,321 arrangements have one isomorphism, the others 2 to 120; all were tested.)  The three lines that do
not agree are the lines 0, 1 and 4 (counted from 0) of `data/wit_6_sig7.txt`: they carry the number 171083, but the
map of the drawing is not isomorphic to that code, so they are not drawings of this arrangement (the lines 2, 3, 5 of
the same file are).  This is a remark on that data file; it does not concern the tables.

What was found about the numbering.  In `wit_6.txt` the order of the circles of a drawing has nothing to do with the
numbering of the curves of the code: all 720 permutations occur, the identity is among the bijections for only 816
drawings, and about half of the drawings are mirror images of the code read counterclockwise (291,526 only mirrored,
290,685 only not mirrored, 14,771 both).  The repository's verifier (`src/verify.cpp`) and `independent-check` compare
canonical forms of the maps, which do not depend on the numbering or on a reflection; so the numbering has to be
found by an isomorphism of maps, as was done here.  In most of the other files the circles do stand in the order of
the code (identity among the bijections for 4,516 of the 4,699 drawings; all of `wit_6_torch.txt`, `wit_6_flip.txt`,
`wit_6_pw3.txt`, `wit_6_extra.txt`, `wit_6_mlp.txt`, `witint_6.txt`; not in `wit_6_fibre.txt`).  594,013 of the
tables of `wit_6.txt` have fewer names than the map has faces (two regions with the same name).

Control (`test_b_control.py 300 7`): the comparison depends on the numbering.  With two curves of the code exchanged
it fails in 29,774 of 29,850 cases from 1,990 drawings; in the other 76 the exchange is a symmetry of the table.

The run: the output `data/test_b_all.txt` is from 28 December, 23:00 to 23:07, with 2 processes (6 min 12 s); it is
identical, line by line, to the output of an earlier version of the sampler that chose its directions with doubles
(`data/test_b_all_old_sampler.txt`; that version left 5 drawings of the other files undecided, the present one none).

**(c) Triples** (`test_c.py`, `test_c_all.sh`).  The crossing pairs and the rows `K`/`N` of all triples that follow
from the tables are, line by line, the output of `ineq` (`independent-check/ineq.cpp` on `ops.h`, `amap.h`, built
again as `lean-angle-work/bin/ineq`): for the 8,761 undrawable arrangements (120,286 pairs, 15,246 triples with all
eight kinds, 119,113 with a missing kind) and for all 609,423 arrangements of `arr_6.txt` (8,100,385 pairs,
8,740,318 triples: 1,877,149 with all eight kinds, 6,863,169 with a missing kind): **0 differences**.  The checker
uses a table only through its pairs and triples.  Two limits of this test: the two programs use the same method (see
above); and a row `N` of `ineq` has the same text for a missing kind and for its opposite, so the test does not see
which of the two is missing (the Lean row `N i j k a b c` is valid for one of them only; this is covered by the
complete tables of (b), (e), (f)).  What is independent in (c): "crossing" read from the table (all four kinds occur)
agrees with "crossing" read from the map (a common crossing point).

**(d) Five-circle parts** (`test_d.py`, an extra test).  Leaving out one circle of a six-circle table gives one of
the four tables of `FiveCircles.lean` (up to renumbering and exchange of sides) for exactly 4,652 of the 609,423
arrangements, and these are exactly the arrangements of `data/inherit_6.txt`.

**(e) Complete tables against a second program** (`dump_tables.cpp`, `test_e.py`, an extra test).  The tables of
`tables.py` (Python) are identical to those computed with `analyse()` of `independent-check/ops.h` (C++) for all 984
codes of `arr_5.txt` and all 609,423 codes of `arr_6.txt` (14,164,353 names of regions, 0 tables differ).  Same method
in both programs.

**(f) A table program with another method** (by the referee: `lean-angle-work/scratch/review/mytable.py`,
`compare_all.py`, `check_entries.py`).  No faces are traced: for every curve the darts of the other curves are marked
left or right of it, the mark is carried along the other curves, and the names are read at the corners.  It gives
the same tables as `tables.py` for all 984 + 609,423 codes, and the same lists of regions as the Lean data modules
(parsed from the `.lean` files) for all 7,842 entries; the referee's own copy of the checker accepts all 7,842
certificates.  The referee also compared drawings with tables by its own geometric program (`geo_check.py`: numbers
with 120 digits, random points besides the corners, all 720 renumberings instead of isomorphisms) for every 4th and
every 13th line of `wit_6.txt` (149,246 + 45,922 drawings) and for the other files: agreement, except for the three
lines of `wit_6_sig7.txt` named above and for `witint_6.txt`, which that program left undecided (`test_b.py` decides
all 58 lines of it).

**(g) No clash with a drawn arrangement.**  If an arrangement with a drawing had the table of an entry, the drawing
would contradict the theorem.  No arrangement outside the list has the table of an entry (checked literally over
all 609,423 codes), and none has a table that goes over into the table of an entry by renumbering the circles and
exchanging sides (the referee's `collide.py`; up to these changes the 7,305 tables fall into 6,629 classes).

**Read-back** (`readback.lean`, `readback.py`).  The 7,842 entries as Lean has them (numbers, regions, rows, written
to a file by `#eval`) are the numbers of `lean/angle_covered_6.txt`, each with the table that `tables.py` computes
from its code and with the certificate of `data/certs_lean.json`; a Python copy of the checker accepts all of them.
This tests the exporter and what Lean has stored, not the table program.

`data/excl_upper.txt` (six circles: 8,761 numbers), `independent-check/results/my_undrawn.txt` and the union of the
ten class files `inherit_6.txt`, `angle_nonreal_6.txt`, `flow_nonreal_6.txt`, `prod_nonreal_6.txt`,
`lorentz_nonreal_6.txt`, `qlp_nonreal_6.txt`, `tangent_nonreal_6.txt`, `keyflow_nonreal_6.txt`, `hyp_nonreal_6.txt`,
`collapse_nonreal_6.txt` (which are disjoint) are the same set of 8,761 arrangements.  (The other files
`*_nonreal_6.txt` are empty, or, like `aux_nonreal_6.txt`, repeat numbers of these classes.)

## 4. Files

| file | content |
|---|---|
| `lean/CircleCount/Krupp.lean` | Lemma 7.1 (a) for three circles: `sum_gt_pi`, `polar_real`, `Circle.missing_of_det_neg`, `Circle.det_pos_of_regions`, `Circle.krupp_sum`, `Circle.angle_sum_gt` |
| `lean/CircleCount/SixAngles.lean` | `TableN`, `DrawableN`, `Table6`, `Drawable6`, `CrossN`, `MissingN`, `AllEightN`, `sideN`, `anglesN` |
| `lean/CircleCount/AngleCert/Checker.lean` | the program: `Row`, `Cert`, `checkAngle`, `Entry` (no Mathlib) |
| `lean/CircleCount/AngleCert/Sound.lean` | `region`, `table`, meaning of the rows, `checkAngle_sound`, `checkAngle_sound6`, `checkTable_sound`, `not_drawable_of_all` |
| `lean/CircleCount/AngleCert/Data/P00.lean` … `P15.lean` | generated: the 7,842 entries, the kernel checks (2.8 MB) |
| `lean/CircleCount/AngleCert/All.lean` | generated: `entries`, `not_drawable_entries`, the counts, one entry written out |
| `lean/CircleCount/AngleCert/Test.lean` | tests inside Lean (1.6) |
| `lean/CircleCount/AngleCert/TestCrossing.lean` | a drawable table with two crossing circles, by the referee (1.6) |
| `lean/angle_covered_6.txt` | the 7,842 covered arrangements: lines `6 number N` (6,298; no `K` row) or `6 number K` (1,544) |
| `lean/angle_not_covered_6.txt` | the 919 undrawable arrangements that are not covered: lines `6 number class` |
| `lean-angle-work/scripts/` | `tables.py` (tables from codes), `lp_nonly.py`, `convert.py`, `export_lean.py`, `lists.py`, `build_lean.sh`, the tests `test_a.py`, `test_b.py`, `test_b_control.py`, `test_c.py`, `test_c_all.sh`, `test_d.py`, `dump_tables.cpp` + `test_e.py`, `test_g.py`, `readback.lean` + `readback.py`, `lp_rest.py`, `axioms.lean`, and `ident.py` (the identity of 1.2 in sympy) |
| `lean-angle-work/scratch/review/` | the files of the referee: `mytable.py`, `compare_all.py`, `check_entries.py`, `geo_check.py`, `collide.py`, `parse_lean.py`, `referee1.lean` … `referee6.lean`, logs |
| `lean-angle-work/data/` | `ineq_undrawn.txt`, `nonly_certificates.json`, `certs_lean.json` (what the Lean data is made of), `certs_lean_stored.json` (the stored certificates converted as they are, written by `convert.py stored`), `test_b_all.txt`, `test_b_others.txt`, `readback.txt` |

The new modules are not imported by `CircleCount.lean` (existing files were not to be changed); they are built by
name.

## 5. How to regenerate and rebuild

```sh
cd lean-angle-work                     # next to six-circle-arrangements and independent-check
PY=../bin/python3.13                   # numpy, scipy, sympy, python-flint
# the certificates of the independent check: ../independent-check/results/angle_certificates.json
$PY scripts/lp_nonly.py                # certificates without K rows -> data/nonly_certificates.json
$PY scripts/convert.py                 # tables + rows -> data/certs_lean.json (each one checked by a Python copy of the checker)
$PY scripts/export_lean.py ../six-circle-arrangements/lean/CircleCount/AngleCert/Data 500
                                       # -> Data/P00.lean … P15.lean and All.lean
$PY scripts/lists.py                   # -> lean/angle_covered_6.txt, lean/angle_not_covered_6.txt
scripts/build_lean.sh                  # builds the new modules one at a time, log with times in logs/build.log
# or: cd ../six-circle-arrangements/lean
#     lake build CircleCount.AngleCert.All CircleCount.AngleCert.Test CircleCount.AngleCert.TestCrossing
#     (this builds up to 16 data modules at the same time, about 1 GB each)

# tests of Section 3
$PY scripts/test_a.py
$PY scripts/test_b.py 1 0 2            # all drawings of wit_6.txt, 2 processes -> data/test_b_1_0.txt ("25 0 2": every 25th)
$PY scripts/test_b.py 1 0 2 data/test_b_others.txt others      # the drawings of the other files
$PY scripts/test_b_control.py 300 7
clang++ -O2 -std=c++17 -Xclang -fopenmp -I/opt/homebrew/opt/libomp/include -L/opt/homebrew/opt/libomp/lib -lomp \
    -I../independent-check -o bin/ineq ../independent-check/ineq.cpp
./bin/ineq codes ../six-circle-arrangements/data/arr_6.txt ../independent-check/results/my_undrawn.txt > data/ineq_undrawn.txt
$PY scripts/test_c.py ; scripts/test_c_all.sh ; $PY scripts/test_d.py
clang++ -O2 -std=c++17 -I../independent-check -o bin/dump_tables scripts/dump_tables.cpp
./bin/dump_tables ../six-circle-arrangements/data/arr_6.txt | $PY scripts/test_e.py ../six-circle-arrangements/data/arr_6.txt
$PY scripts/test_g.py
(cd ../six-circle-arrangements/lean && lake env lean ../../lean-angle-work/scripts/readback.lean) && $PY scripts/readback.py
$PY scripts/lp_rest.py                 # the 919 arrangements that are not covered: their linear programs are feasible
(cd ../six-circle-arrangements/lean && lake env lean ../../lean-angle-work/scripts/axioms.lean) > logs/axioms.log
```

The stored certificates as they are (3,998 with a `K` row) are accepted by the kernel as well.  This was checked
apart from the repository:

```sh
$PY scripts/convert.py stored          # -> data/certs_lean_stored.json
$PY scripts/export_lean.py scratch/stored/Data 500 'decide +kernel' 0 data/certs_lean_stored.json
cd ../six-circle-arrangements/lean; for f in ../../lean-angle-work/scratch/stored/Data/P*.lean; do lake env lean $f; done
```

All 16 modules (157 kernel checks) compile without a message (`logs/build_stored_certs.log`).

## 6. Timings

Measured on 28 December 2026 on the Mac of the project (12 cores, 16 GB, other jobs running at load about 7),
with `scripts/build_lean.sh` after the build products of the new modules had been removed (Mathlib and the old modules
were not touched); one Lean process at a time (`logs/build.log`):

| module | time | largest resident memory |
|---|---|---|
| `CircleCount.Krupp` | 24 s | 5.7 GB (*) |
| `CircleCount.SixAngles` | 8 s | 5.7 GB (*) |
| `CircleCount.AngleCert.Checker` | 1 s | 0.7 GB |
| `CircleCount.AngleCert.Sound` | 8 s | 5.9 GB (*) |
| `CircleCount.AngleCert.Data.P00` … `P15` | 5 to 9 s each, 113 s together | 0.84 to 1.02 GB each |
| `CircleCount.AngleCert.All` | 35 s | 6.6 GB (*) |
| `CircleCount.AngleCert.Test` | 14 s | 5.8 GB (*) |
| all, one after the other | 3 min 23 s | |
| `CircleCount.AngleCert.TestCrossing` (added later, not in this run) | 35 s | (*) |

(*) Every module that imports Mathlib shows about 5.8 GB, because the `.olean` files of Mathlib are mapped into
memory (a file with `import CircleCount.Angles` and one more line: 5.8 GB, 9 s); this is not memory of its own.

This is one measurement, with the files of Mathlib not yet in the cache of the system for the first modules.  With
`lake env lean` on the same files shortly afterwards the referee measured Krupp 4 s, SixAngles 5 s, Sound 5 s, All
12 s, Test 6 s, and 4 to 7 s for a data module.  After the review the comments of `All.lean` were changed and
`TestCrossing.lean` was added; `logs/build_final.log` is the log of that last (incremental) build.

The kernel needs about 15 ms per certificate.  With one theorem per 500 entries instead of one per 50 a data module
took 8 to 12 s and 1.7 to 2.8 GB (`logs/build_v2_500_per_theorem.log`): the kernel keeps what it has computed until a
theorem is finished.  A first version of the data modules imported Mathlib and failed on the recursion depth of the
elaborator for a list of 500 entries; hence `set_option maxRecDepth` in the data modules and the split of the checker
into a program without Mathlib and a soundness proof.

Programs outside Lean (rounded, from the terminal; only the time of `test_b.py` is in a log): `lp_nonly.py` 6 s,
`convert.py` 4 s, `export_lean.py` 1 s, `test_a.py` 1 s, `test_b.py` on the 596,982 drawings of `wit_6.txt` 6 min 12 s
with 2 processes (`logs/test_b_all.time`) and 3 s on the other files, `test_c.py` 2 s, `test_c_all.sh` 2 min 45 s,
`test_d.py` 33 s, `test_e.py` on `arr_6.txt` 30 s, `test_g.py` 30 s, `readback` 17 s.

## 7. What is not covered

919 of the 8,761 undrawable arrangements have no certificate of this kind: `lean/angle_not_covered_6.txt`.  For all
of them the linear program with the rows `K`, `N` and the bounds is feasible (`lp_rest.py`, floating point: every row
can be satisfied with a slack of at least π/60).  By the classes of the repository: flow 427,
prod 173, lorentz 114, qlp 66, tangent 65, keyflow 35, hyp 21, collapse 18.  Covered: all 4,652 of inherit, all 1,531
of angle, 1,657 of the 2,084 of flow, 2 of the 116 of lorentz.  Nothing was done in Lean for the 919, and the other
relations of Section 7 of the paper (quadruples of circles, turning tangents, chords, cross-ratios) are not in Lean.

Also not done: a proof in Lean that the table is the table of the arrangement (Section 2, point 1); this would need
the combinatorial maps and the Jordan curve theorem for arrangements of circles in Lean.

## 8. The review

On 28 December, after the build, a referee (a separate session; it was given the files and the claim, and no account
of how the work was done) read the definitions and statements, compared this text with the sources and the logs, and
tested the table program.  Its files are in `lean-angle-work/scratch/review/`.  The result:

* No finding against the main claim.  The theorem says what is written at the top, it is not vacuous, and the 7,842
  tables are the tables of the arrangements with those numbers according to a table program of the referee's own
  (test (f)).  The referee compiled all new Lean files again from their sources, printed the axioms, and tried about
  40 inputs made to deceive the checker (`referee2.lean`); all behaved as they should.  Two things it notes: a
  certificate stays accepted when a region that no row uses is removed from the table (the checker sees only pairs
  and triples), and `checkAngle 7 regs c` can be true for a table of six circles (harmless: `Entry.check` fixes 6).
* It proved in Lean that `Drawable6` holds for a table with a crossing pair and for a table with an exchange of
  sides; this is now `AngleCert/TestCrossing.lean`.
* Corrected after its report: the text said "7,842 tables" where there are 7,842 entries with 7,305 different tables;
  the description of the run of test (b) and of the check of the stored certificates (the first log did not show
  one of the 16 modules being compiled; the check was repeated for all 16, Section 5); "the ten class files"; the
  limits of the tests (c), (e), of the control and of the read-back, which are now stated in Section 3; several
  quotations and names in Section 1.
* Added after its report: test (b) now also runs over the other files of drawings, so that it covers every
  arrangement that has a drawing (its sampler now works in ball arithmetic throughout); tests (f) and (g).
* A finding outside this work: three lines of `data/wit_6_sig7.txt` are not drawings of the arrangement whose number
  they carry (Section 3 (b)).

