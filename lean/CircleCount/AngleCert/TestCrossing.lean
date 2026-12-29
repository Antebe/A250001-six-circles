import CircleCount.AngleCert.Sound

/-!
# A table with two crossing circles that can be drawn

`Test.lean` shows that `Drawable6` holds for six circles with a common centre; there no two circles cross.
Here is a second example, in which two circles cross (so that `Arrangement.cross` is used with two common points) and
in which, in a second version of the table, inside and outside of one circle are exchanged (`f = {5}`):

* circles 0 and 1: radius 5, centres (0, 0) and (6, 0); they meet in (3, 4) and (3, -4);
* circles 2, 3, 4, 5: centre (3, 0), radii 20, 30, 40, 50; they contain the first two.

`drawable_six`, `drawable_six_flipped`: the two tables are `Drawable6`.  `cross_six`: the circles 0 and 1 cross in the
table.  `no_certificate_six`: so the checker accepts no certificate for this table, although it has valid rows.

This file was written by the referee of the work (an independent check of the statements), to test that `Drawable6`
is not vacuous in the presence of crossings; see `lean/ANGLES.md`, Section 3.
-/

open CircleCount CircleCount.AngleCert CircleCount.Circle

namespace CircleCount.AngleCert.TestCrossing

noncomputable def circ (a r : ℝ) (hr : 0 < r) : Circle := ⟨!₂[a, 0], r, hr⟩

theorem pow_circ (a r : ℝ) (hr : 0 < r) (p : Plane) : (circ a r hr).pow p = (p 0 - a) ^ 2 + (p 1) ^ 2 - r ^ 2 := by
  simp [circ, Circle.pow]

noncomputable def cs : Fin 6 → Circle :=
  ![circ 0 5 (by norm_num), circ 6 5 (by norm_num), circ 3 20 (by norm_num), circ 3 30 (by norm_num),
    circ 3 40 (by norm_num), circ 3 50 (by norm_num)]

theorem pc0 (p : Plane) : (cs 0).pow p = (p 0) ^ 2 + (p 1) ^ 2 - 25 := by
  show (circ 0 5 _).pow p = _; rw [pow_circ]; ring
theorem pc1 (p : Plane) : (cs 1).pow p = (p 0 - 6) ^ 2 + (p 1) ^ 2 - 25 := by
  show (circ 6 5 _).pow p = _; rw [pow_circ]; ring
theorem pc2 (p : Plane) : (cs 2).pow p = (p 0 - 3) ^ 2 + (p 1) ^ 2 - 400 := by
  show (circ 3 20 _).pow p = _; rw [pow_circ]; ring
theorem pc3 (p : Plane) : (cs 3).pow p = (p 0 - 3) ^ 2 + (p 1) ^ 2 - 900 := by
  show (circ 3 30 _).pow p = _; rw [pow_circ]; ring
theorem pc4 (p : Plane) : (cs 4).pow p = (p 0 - 3) ^ 2 + (p 1) ^ 2 - 1600 := by
  show (circ 3 40 _).pow p = _; rw [pow_circ]; ring
theorem pc5 (p : Plane) : (cs 5).pow p = (p 0 - 3) ^ 2 + (p 1) ^ 2 - 2500 := by
  show (circ 3 50 _).pow p = _; rw [pow_circ]; ring

theorem mem_both {p : Plane} : (cs 0).pow p = 0 ∧ (cs 1).pow p = 0 ↔ p = !₂[3, 4] ∨ p = !₂[3, -4] := by
  rw [pc0, pc1]
  constructor
  · rintro ⟨h₀, h₁⟩
    have hx : p 0 = 3 := by linear_combination (h₀ - h₁) / 12
    have hy : (p 1 - 4) * (p 1 + 4) = 0 := by rw [hx] at h₀; linear_combination h₀
    rcases mul_eq_zero.1 hy with h | h
    · left; ext i; fin_cases i <;> simp <;> linarith
    · right; ext i; fin_cases i <;> simp <;> linarith
  · rintro (rfl | rfl) <;> simp <;> norm_num

theorem inter : (cs 0).curve ∩ (cs 1).curve = ({!₂[3, 4], !₂[3, -4]} : Set Plane) := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, mem_curve]
  exact mem_both

theorem ne : (!₂[3, 4] : Plane) ≠ !₂[3, -4] := by
  intro h
  have h1 : (!₂[(3 : ℝ), 4] : Plane) 1 = (!₂[(3 : ℝ), -4] : Plane) 1 := by rw [h]
  simp at h1
  norm_num at h1

/-- two circles other than the pair 0, 1 have no common point -/
theorem no_common (i j : Fin 6) (h : i ≠ j) (h' : ¬(i.val ≤ 1 ∧ j.val ≤ 1)) (p : Plane)
    (hp : (cs i).pow p = 0) (hq : (cs j).pow p = 0) : False := by
  revert h h' hp hq
  fin_cases i <;> fin_cases j <;> simp [pc0, pc1, pc2, pc3, pc4, pc5] <;>
    (try (intro hp hq; nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 + 5), sq_nonneg (p 0 - 5), sq_nonneg (p 0 - 11),
      sq_nonneg (p 0 - 1)]))

theorem disj (i j : Fin 6) (h : i ≠ j) (h' : ¬(i.val ≤ 1 ∧ j.val ≤ 1)) : Disjoint (cs i).curve (cs j).curve :=
  Set.disjoint_left.2 fun p hp hq => no_common i j h h' p (mem_curve.1 hp) (mem_curve.1 hq)

/-- six circles, two of which cross -/
noncomputable def six : Arrangement 6 where
  circle := cs
  cross i j h := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl h
      | exact Or.inr ⟨_, _, ne, inter⟩
      | exact Or.inr ⟨_, _, ne, by rw [Set.inter_comm]; exact inter⟩
      | exact Or.inl (disj _ _ h (by decide))
  simple i j k h₁ h₂ h₃ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨⟨hi, hj⟩, hk⟩
    rw [mem_curve] at hi hj hk
    by_cases c : i.val ≤ 1 ∧ j.val ≤ 1
    · have : ¬(j.val ≤ 1 ∧ k.val ≤ 1) := by
        have := Fin.val_ne_of_ne h₁; have := Fin.val_ne_of_ne h₂; have := Fin.val_ne_of_ne h₃; omega
      exact no_common j k h₂ this p hj hk
    · exact no_common i j h₁ c p hi hj

def T6 : Table6 := {∅, {5}, {4, 5}, {3, 4, 5}, {2, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5}}

theorem table_six : table 6 [0, 32, 48, 56, 60, 61, 62, 63] = T6 := by decide

/-- in the table the circles 0 and 1 cross -/
theorem cross_six : CrossN T6 0 1 := by decide

/-- the regions of the six circles are exactly the table -/
theorem regions_six (s : Finset (Fin 6)) : s ∈ six.regions ↔ s ∈ T6 := by
  constructor
  · rintro ⟨p, -, hs⟩
    have up : ∀ s : Finset (Fin 6), (0 ∈ s → 2 ∈ s) → (1 ∈ s → 2 ∈ s) → (2 ∈ s → 3 ∈ s) → (3 ∈ s → 4 ∈ s) →
        (4 ∈ s → 5 ∈ s) → s ∈ T6 := by decide
    refine up s (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;>
    · rw [hs, mem_disc] at h ⊢
      simp only [six, pc0, pc1, pc2, pc3, pc4, pc5] at h ⊢
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 + 5), sq_nonneg (p 0 - 5), sq_nonneg (p 0 - 11), sq_nonneg (p 0 - 1)]
  · intro h
    simp only [T6, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨!₂[3, 100], fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [six, mem_curve, mem_disc, pc0, pc1, pc2, pc3, pc4, pc5] <;> norm_num
    · refine ⟨!₂[3, 45], fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [six, mem_curve, mem_disc, pc0, pc1, pc2, pc3, pc4, pc5] <;> norm_num
    · refine ⟨!₂[3, 35], fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [six, mem_curve, mem_disc, pc0, pc1, pc2, pc3, pc4, pc5] <;> norm_num
    · refine ⟨!₂[3, 25], fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [six, mem_curve, mem_disc, pc0, pc1, pc2, pc3, pc4, pc5] <;> norm_num
    · refine ⟨!₂[3, 15], fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [six, mem_curve, mem_disc, pc0, pc1, pc2, pc3, pc4, pc5] <;> norm_num
    · refine ⟨!₂[-1, 0], fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [six, mem_curve, mem_disc, pc0, pc1, pc2, pc3, pc4, pc5] <;> norm_num
    · refine ⟨!₂[7, 0], fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [six, mem_curve, mem_disc, pc0, pc1, pc2, pc3, pc4, pc5] <;> norm_num
    · refine ⟨!₂[3, 0], fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [six, mem_curve, mem_disc, pc0, pc1, pc2, pc3, pc4, pc5] <;> norm_num

/-- **`Drawable6` holds for a table with a crossing pair.** -/
theorem drawable_six : Drawable6 T6 :=
  ⟨six, ∅, fun s => by rw [← Finset.bot_eq_empty, symmDiff_bot]; exact regions_six s⟩

/-- the same drawing with inside and outside of circle 5 exchanged in the table (`f = {5}`): the region that is called
`∅` in this table is not the outer one -/
def T6' : Table6 := {{5}, ∅, {4}, {3, 4}, {2, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}}

theorem flip_iff : ∀ s : Finset (Fin 6), s ∈ T6 ↔ symmDiff s {5} ∈ T6' := by decide

theorem drawable_six_flipped : Drawable6 T6' := ⟨six, {5}, fun s => (regions_six s).trans (flip_iff s)⟩

theorem table_six' : table 6 [32, 0, 16, 24, 28, 29, 30, 31] = T6' := by decide

/-- the same table as a list of numbers, as in the data modules -/
theorem drawable_six' : Drawable6 (table 6 [0, 32, 48, 56, 60, 61, 62, 63]) := table_six ▸ drawable_six

/-- so the checker accepts no certificate for this table, although two of its circles cross -/
theorem no_certificate_six (c : Cert) : checkAngle 6 [0, 32, 48, 56, 60, 61, 62, 63] c = false := by
  cases h : checkAngle 6 [0, 32, 48, 56, 60, 61, 62, 63] c
  · rfl
  · exact absurd drawable_six' (checkAngle_sound6 _ c h)

example : cross [0, 32, 48, 56, 60, 61, 62, 63] 0 1 = true := by decide +kernel
example : (Row.lo 0 1).valid 6 [0, 32, 48, 56, 60, 61, 62, 63] = true := by decide +kernel

end CircleCount.AngleCert.TestCrossing
