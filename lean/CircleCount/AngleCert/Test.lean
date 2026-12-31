import CircleCount.AngleCert.Sound

/-!
# Tests of the checker and of the tables

* The tables of the five-circle arrangements 331, 356, 487 and 648, as computed by
  `lean/tools/angle/tables.py` from the codes in `arrangements/arr_5.txt`, are the four tables of `FiveCircles.lean`,
  and the checker proves again that they cannot be drawn.
* The checker refuses certificates that are wrong in various ways.
* `Drawable6` is not always false, and `table` reads a list of numbers as intended: six circles with a common centre.
-/

namespace CircleCount.AngleCert.Test
open CircleCount CircleCount.AngleCert Real

/-! ## Five circles -/

/-- the regions of arrangement 331, from its code -/
def regs331 : List ℕ := [0, 1, 2, 3, 5, 6, 7, 11, 13, 14, 15, 19, 21, 23, 27]
/-- the regions of arrangement 356, from its code -/
def regs356 : List ℕ := [0, 1, 2, 3, 5, 6, 7, 11, 14, 15, 19, 21, 23, 27]
/-- the regions of arrangement 487, from its code -/
def regs487 : List ℕ := [0, 1, 2, 3, 5, 6, 7, 9, 11, 13, 14, 15, 21, 25, 27, 29]
/-- the regions of arrangement 648, from its code -/
def regs648 : List ℕ := [0, 1, 2, 3, 5, 6, 7, 9, 11, 14, 15, 19, 21, 22, 23, 27]

theorem table331_eq : table 5 regs331 = table331 := by decide
theorem table356_eq : table 5 regs356 = table356 := by decide
theorem table487_eq : table 5 regs487 = table487 := by decide
theorem table648_eq : table 5 regs648 = table648 := by decide

/-- the four inequalities of missing regions and the four bounds used in `FiveCircles.lean` for 331, 356, 648 -/
def certA : Cert := [(1, .N 0 1 2 false false true), (1, .N 0 2 3 false false true), (1, .N 1 2 4 false false true),
  (1, .N 2 3 4 true true true), (1, .lo 0 1), (1, .lo 3 4), (1, .hi 0 3), (1, .hi 1 4)]

/-- the same for 487 -/
def certB : Cert := [(1, .N 0 1 2 false false true), (1, .N 0 2 3 false false true), (1, .N 1 2 4 true true true),
  (1, .N 2 3 4 false false true), (1, .lo 0 1), (1, .lo 1 4), (1, .hi 0 3), (1, .hi 3 4)]

/-- `not_drawable_331` again, through the checker -/
theorem not_drawable_331 : ¬ Drawable table331 := by
  have h := checkAngle_sound 5 regs331 certA (by decide +kernel)
  rwa [table331_eq] at h

theorem not_drawable_356 : ¬ Drawable table356 := by
  have h := checkAngle_sound 5 regs356 certA (by decide +kernel)
  rwa [table356_eq] at h

theorem not_drawable_487 : ¬ Drawable table487 := by
  have h := checkAngle_sound 5 regs487 certB (by decide +kernel)
  rwa [table487_eq] at h

theorem not_drawable_648 : ¬ Drawable table648 := by
  have h := checkAngle_sound 5 regs648 certA (by decide +kernel)
  rwa [table648_eq] at h

/-! ## Certificates that must be refused -/

/-- one row left out: the angles do not cancel -/
example : checkAngle 5 regs331 (certA.drop 1) = false := by decide +kernel

/-- a bound left out: the constant is positive -/
example : checkAngle 5 regs331 (certA.take 7) = false := by decide +kernel

/-- a multiplier changed -/
example : checkAngle 5 regs331 ((2, .N 0 1 2 false false true) :: certA.drop 1) = false := by decide +kernel

/-- all multipliers zero: everything cancels, but nothing is proved -/
example : checkAngle 5 regs331 (certA.map fun wr => (0, wr.2)) = false := by decide +kernel

/-- the empty certificate -/
example : checkAngle 5 regs331 [] = false := by decide +kernel

/-- the certificate of 487 does not fit the table of 331: there the region `{1, 2, 4}` of `1, 2, 4` occurs -/
example : checkAngle 5 regs331 certB = false := by decide +kernel
example : (Row.N 1 2 4 true true true).valid 5 regs331 = false := by decide +kernel

/-- a row `K` for three circles with a missing region is not valid, and a row `N` for a region that occurs is not -/
example : (Row.K 0 1 2 false false true).valid 5 regs331 = false := by decide +kernel
example : (Row.N 0 1 2 false false false).valid 5 regs331 = false := by decide +kernel

/-- circles in the wrong order, and a circle that does not exist -/
example : (Row.N 1 0 2 false false true).valid 5 regs331 = false := by decide +kernel
example : (Row.lo 3 5).valid 5 regs331 = false := by decide +kernel

/-- a bound for two circles that do not cross in the table (in 331 the circles 3 and 4 cross, in the table of
six circles with a common centre no two circles cross) -/
example : (Row.lo 3 4).valid 5 regs331 = true := by decide +kernel
example : (Row.lo 3 4).valid 6 [0, 32, 48, 56, 60, 62, 63] = false := by decide +kernel

/-- rows `K` are accepted where all eight kinds of regions occur: three circles in general position
(regions `∅`, `{0}`, `{1}`, `{2}`, `{0,1}`, `{0,2}`, `{1,2}`, `{0,1,2}`), where the inequalities have solutions,
so no certificate exists; this sum of rows is not one -/
example : (Row.K 0 1 2 true false true).valid 3 [0, 1, 2, 3, 4, 5, 6, 7] = true := by decide +kernel
example : checkAngle 3 [0, 1, 2, 3, 4, 5, 6, 7]
    [(1, .K 0 1 2 true true true), (1, .hi 0 1), (1, .hi 0 2), (1, .hi 1 2)] = false := by decide +kernel

/-! ## A table that can be drawn -/

/-- `table` reads the list `[0, 32, 48, 56, 60, 62, 63]` as the regions of six circles with a common centre. -/
theorem table_concentric : table 6 [0, 32, 48, 56, 60, 62, 63] =
    {∅, {5}, {4, 5}, {3, 4, 5}, {2, 3, 4, 5}, {1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5}} := by decide

/-- `Drawable6` is not always false: six circles with a common centre. -/
theorem drawable6_concentric :
    Drawable6 {∅, {5}, {4, 5}, {3, 4, 5}, {2, 3, 4, 5}, {1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5}} := by
  refine ⟨concentric 6, ∅, fun s => ?_⟩
  rw [← Finset.bot_eq_empty, symmDiff_bot]
  constructor
  · -- a point inside a circle is inside all larger ones
    rintro ⟨p, -, hs⟩
    have up : ∀ s : Finset (Fin 6), (∀ i j, i ≤ j → i ∈ s → j ∈ s) →
        s ∈ ({∅, {5}, {4, 5}, {3, 4, 5}, {2, 3, 4, 5}, {1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5}} : Table6) := by decide
    refine up s fun i j hij hi => (hs j).2 ?_
    have h : dist p 0 < (i : ℝ) + 1 := (hs i).1 hi
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact (by linarith : dist p 0 < (j : ℝ) + 1)
  · -- the point with the distance `k + 1/2` from the centre
    intro h
    obtain ⟨k, hk⟩ : ∃ k : Fin 7, ∀ i : Fin 6, i ∈ s ↔ k.val ≤ i.val := by revert s; decide
    have d : dist (!₂[(k : ℝ) + 1 / 2, 0] : Plane) 0 = k + 1 / 2 := by
      rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, Real.norm_eq_abs, sq_abs]
      rw [zero_pow two_ne_zero, add_zero, sqrt_sq (by positivity)]
    refine ⟨!₂[(k : ℝ) + 1 / 2, 0], fun i h => ?_, fun i => ?_⟩
    · have : (k : ℝ) + 1 / 2 = i + 1 := d.symm.trans h
      have : 2 * k.val = 2 * i.val + 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 2 * i + 1)
      omega
    · rw [hk]
      change _ ↔ dist _ (0 : Plane) < (i : ℝ) + 1
      rw [d]
      constructor <;> intro h
      · have : (k : ℝ) ≤ i := by exact_mod_cast h
        linarith
      · by_contra h'
        have : (i : ℝ) + 1 ≤ k := by exact_mod_cast not_le.1 h'
        linarith

/-- The same table in the form of the data modules; so the checker can accept no certificate for it. -/
theorem drawable6_concentric' : Drawable6 (table 6 [0, 32, 48, 56, 60, 62, 63]) :=
  table_concentric ▸ drawable6_concentric

theorem no_certificate_concentric (c : Cert) : checkAngle 6 [0, 32, 48, 56, 60, 62, 63] c = false := by
  cases h : checkAngle 6 [0, 32, 48, 56, 60, 62, 63] c
  · rfl
  · exact absurd drawable6_concentric' (checkAngle_sound6 _ c h)

end CircleCount.AngleCert.Test
