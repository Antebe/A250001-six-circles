import CircleCount.FiveCircles
import CircleCount.Krupp

/-!
# Angles from a table of regions, for six circles (and for any number of circles)

`FiveCircles.lean` describes an arrangement of five circles by the table of its regions and shows that a drawing
gives an angle for any two crossing circles and one inequality for each missing region of three circles.

Here the same is done for `n` circles (`TableN`, `DrawableN`, `CrossN`, `MissingN`, `sideN`, `anglesN`), with one
more kind of inequality: if all eight kinds of regions of three circles occur in the table (`AllEightN`), then the
three angles of each kind have a sum greater than `π` (`Krupp.lean`).

`Table6` and `Drawable6` are the case of six circles, written out.
-/

namespace CircleCount
open Real CircleCount.Circle

/-- A table of regions of `n` circles.  A region is named by the set of circles that contain it; two regions with
the same name are written once. -/
abbrev TableN (n : ℕ) := Finset (Finset (Fin n))

/-- Some `n` circles have exactly the regions of `T`, after inside and outside were exchanged for the circles
in `f`. -/
def DrawableN {n : ℕ} (T : TableN n) : Prop :=
  ∃ (A : Arrangement n) (f : Finset (Fin n)), ∀ s, s ∈ A.regions ↔ symmDiff s f ∈ T

/-- A table of regions of six circles. -/
abbrev Table6 := Finset (Finset (Fin 6))

/-- Some six circles have exactly the regions of `T`, after inside and outside were exchanged for the circles
in `f`. -/
def Drawable6 (T : Table6) : Prop :=
  ∃ (A : Arrangement 6) (f : Finset (Fin 6)), ∀ s, s ∈ A.regions ↔ symmDiff s f ∈ T

theorem drawable6_iff (T : Table6) : Drawable6 T ↔ DrawableN T := Iff.rfl

/-- For five circles this is the definition of `FiveCircles.lean`. -/
theorem drawable_iff (T : Table) : Drawable T ↔ DrawableN T := Iff.rfl

/-! ## From a table to angles -/

/-- In `T` all four kinds of regions of the circles `i` and `j` occur. -/
def CrossN {n : ℕ} (T : TableN n) (i j : Fin n) : Prop :=
  ∀ u ⊆ ({i, j} : Finset (Fin n)), ∃ t ∈ T, t ∩ {i, j} = u

/-- In `T` no region lies inside exactly the circles `m` among `i, j, k`. -/
def MissingN {n : ℕ} (T : TableN n) (i j k : Fin n) (m : Finset (Fin n)) : Prop :=
  ∀ t ∈ T, t ∩ {i, j, k} ≠ m

/-- In `T` all eight kinds of regions of the circles `i`, `j` and `k` occur. -/
def AllEightN {n : ℕ} (T : TableN n) (i j k : Fin n) : Prop :=
  ∀ u ⊆ ({i, j, k} : Finset (Fin n)), ∃ t ∈ T, t ∩ {i, j, k} = u

instance {n : ℕ} (T : TableN n) (i j) : Decidable (CrossN T i j) := by unfold CrossN; infer_instance
instance {n : ℕ} (T : TableN n) (i j k m) : Decidable (MissingN T i j k m) := by
  unfold MissingN; infer_instance
instance {n : ℕ} (T : TableN n) (i j k) : Decidable (AllEightN T i j k) := by
  unfold AllEightN; infer_instance

/-- the angle of a region at the crossings of `i`, `j`: `x` for equal sides, `π - x` for different sides -/
noncomputable def sideN {n : ℕ} (m : Finset (Fin n)) (i j : Fin n) (x : ℝ) : ℝ :=
  if i ∈ m ↔ j ∈ m then x else π - x

/-- If all eight kinds of regions of three circles occur, then all four kinds of the first two. -/
theorem AllEightN.cross {n : ℕ} {T : TableN n} {i j k : Fin n} (h : AllEightN T i j k) : CrossN T i j := by
  intro u hu
  obtain ⟨t, ht, e⟩ := h u (hu.trans (by intro l; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
  refine ⟨t, ht, ?_⟩
  rw [← e] at hu ⊢
  ext l
  have := @hu l
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at this ⊢
  tauto

theorem AllEightN.rotate {n : ℕ} {T : TableN n} {i j k : Fin n} (h : AllEightN T i j k) : AllEightN T j k i := by
  have e : ({j, k, i} : Finset (Fin n)) = {i, j, k} := by
    ext l; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  unfold AllEightN; rw [e]; exact h

theorem CrossN.symm {n : ℕ} {T : TableN n} {i j : Fin n} (h : CrossN T i j) : CrossN T j i := by
  unfold CrossN; rw [Finset.pair_comm]; exact h

/-- What a drawing of a table gives: an angle in `(0, π)` for any two circles that cross, one inequality for each
missing region of three circles, and eight inequalities for three circles with all eight kinds of regions. -/
theorem anglesN {n : ℕ} {T : TableN n} (h : DrawableN T) : ∃ θ : Fin n → Fin n → ℝ,
    (∀ i j, θ i j = θ j i) ∧
    (∀ i j, i ≠ j → CrossN T i j → 0 < θ i j ∧ θ i j < π) ∧
    (∀ i j k m, i ≠ j → j ≠ k → i ≠ k → CrossN T i j → CrossN T i k → CrossN T j k →
      m ⊆ {i, j, k} → MissingN T i j k m →
      sideN m i j (θ i j) + sideN m i k (θ i k) + sideN m j k (θ j k) < π) ∧
    ∀ i j k m, i ≠ j → j ≠ k → i ≠ k → AllEightN T i j k →
      π < sideN m i j (θ i j) + sideN m i k (θ i k) + sideN m j k (θ j k) := by
  obtain ⟨A, f, hA⟩ := h
  -- a region of the table gives a point outside the curves
  have pt (t) (ht : t ∈ T) :
      ∃ p, ∀ i, if i ∈ symmDiff t f then (A.circle i).pow p < 0 else 0 < (A.circle i).pow p := by
    obtain ⟨p, hp, hs⟩ := (hA (symmDiff t f)).2 (by rwa [symmDiff_symmDiff_cancel_right])
    refine ⟨p, fun i => ?_⟩
    split_ifs with hi
    · exact mem_disc.1 ((hs i).1 hi)
    · exact lt_of_le_of_ne (not_lt.1 fun h => hi ((hs i).2 (mem_disc.2 h))) fun h => hp i (mem_curve.2 h.symm)
  -- a point on given sides of the circles in `w`, if all kinds of regions of these circles occur in the table
  have q (w v : Finset (Fin n)) (hw : ∀ u ⊆ w, ∃ t ∈ T, t ∩ w = u) :
      ∃ p, ∀ l ∈ w, if l ∈ v then (A.circle l).pow p < 0 else 0 < (A.circle l).pow p := by
    obtain ⟨t, ht, e⟩ := hw (symmDiff v f ∩ w) Finset.inter_subset_right
    obtain ⟨p, hp⟩ := pt t ht
    refine ⟨p, fun l hl => ?_⟩
    have k : l ∈ symmDiff t f ↔ l ∈ v := by
      have := Finset.ext_iff.1 e l
      simp only [Finset.mem_inter, hl, and_true, Finset.mem_symmDiff] at this ⊢
      tauto
    simpa only [k] using hp l
  -- circles that cross in the table cross in the drawing
  have cr {i j} (hij : i ≠ j) (h : CrossN T i j) : (A.circle i).Crossing (A.circle j) := by
    have q' (v : Finset (Fin n)) : ∃ p, (if i ∈ v then (A.circle i).pow p < 0 else 0 < (A.circle i).pow p) ∧
        if j ∈ v then (A.circle j).pow p < 0 else 0 < (A.circle j).pow p := by
      obtain ⟨p, hp⟩ := q {i, j} v h
      exact ⟨p, hp i (Finset.mem_insert_self i _), hp j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩
    refine crossing_of_regions ?_ ?_ ?_
    · simpa using q' {i, j}
    · simpa [hij.symm] using q' {i}
    · simpa [hij] using q' {j}
  -- the sign of the outer side of circle `i` in the table
  let σ (i : Fin n) : ℝ := if i ∈ f then -1 else 1
  have hσ i : σ i ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  have sq {i j x} (hx : x ^ 2 < 1) : (σ i * σ j * x) ^ 2 < 1 := by rw [mul_pow, mul_pow, hσ, hσ]; linarith
  -- the sides of a region
  have hs (m : Finset (Fin n)) i : (if i ∈ m then -σ i else σ i) ^ 2 = 1 := by split_ifs <;> simp [hσ]
  have ang (m : Finset (Fin n)) (i j : Fin n) (x : ℝ) : sideN m i j (arccos (σ i * σ j * x)) =
      arccos ((if i ∈ m then -σ i else σ i) * (if j ∈ m then -σ j else σ j) * x) := by
    by_cases hi : i ∈ m <;> by_cases hj : j ∈ m <;> simp [sideN, hi, hj, arccos_neg]
  have hno {i j k} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p : Plane) (h₁ : (A.circle i).pow p = 0)
      (h₂ : (A.circle j).pow p = 0) : (A.circle k).pow p ≠ 0 := fun h₃ =>
    Set.eq_empty_iff_forall_notMem.1 (A.simple i j k hij hjk hik) p
      ⟨⟨mem_curve.2 h₁, mem_curve.2 h₂⟩, mem_curve.2 h₃⟩
  refine ⟨fun i j => arccos (σ i * σ j * (A.circle i).cosLens (A.circle j)), fun i j => ?_, fun i j hij h => ?_,
    fun i j k m hij hjk hik cij cik cjk sub hm => ?_, fun i j k m hij hjk hik hall => ?_⟩
  · change arccos (σ i * σ j * (A.circle i).cosLens (A.circle j)) =
      arccos (σ j * σ i * (A.circle j).cosLens (A.circle i))
    rw [cosLens_comm, mul_comm (σ i)]
  · obtain ⟨l, r⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (sq (i := i) (j := j) (cr hij h).cosLens_sq))
    exact ⟨arccos_pos.2 r, lt_of_le_of_ne (arccos_le_pi _) fun e => by rw [arccos_eq_pi] at e; linarith⟩
  · -- a missing region
    simp only [ang]
    refine angle_sum (cr hij cij) (cr hik cik) (cr hjk cjk) (hno hij hjk hik) (hs m i) (hs m j) (hs m k)
      fun p h₁ h₂ h₃ => ?_
    -- a point in the region could be moved away from the other curves, and the region would be in the table
    have op i : IsOpen {p | 0 < (if i ∈ m then -σ i else σ i) * (A.circle i).pow p} :=
      isOpen_lt continuous_const (continuous_const.mul (A.circle i).continuous_pow)
    obtain ⟨q, ⟨⟨q₁, q₂⟩, q₃⟩, hq⟩ :=
      A.dense.inter_open_nonempty _ (((op i).inter (op j)).inter (op k)) ⟨p, ⟨h₁, h₂⟩, h₃⟩
    rw [Set.mem_iInter] at hq
    classical
    let r : Finset (Fin n) := Finset.univ.filter fun i => q ∈ (A.circle i).disc
    have hr : symmDiff r f ∈ T := (hA r).1 ⟨q, hq, by simp [r]⟩
    have mem {l} (hl : 0 < (if l ∈ m then -σ l else σ l) * (A.circle l).pow q) : l ∈ symmDiff r f ↔ l ∈ m := by
      have : l ∈ r ↔ (A.circle l).pow q < 0 := by simp [r, mem_disc]
      rw [Finset.mem_symmDiff, this]
      by_cases h : l ∈ m <;> by_cases h' : l ∈ f <;> simp [σ, h, h'] at hl ⊢ <;> linarith
    refine hm _ hr (Finset.ext fun l => ?_)
    rw [Finset.mem_inter]
    refine ⟨fun ⟨a, b⟩ => ?_, fun a => ⟨?_, sub a⟩⟩ <;>
      [skip; have b := sub a] <;> simp only [Finset.mem_insert, Finset.mem_singleton] at b <;>
      rcases b with rfl | rfl | rfl
    exacts [(mem q₁).1 a, (mem q₂).1 a, (mem q₃).1 a, (mem q₁).2 a, (mem q₂).2 a, (mem q₃).2 a]
  · -- all eight kinds of regions
    simp only [ang]
    refine angle_sum_gt (cr hij hall.cross) (cr hik hall.rotate.rotate.cross.symm) (cr hjk hall.rotate.cross)
      (hno hij hjk hik) (fun s₁ s₂ s₃ h₁ h₂ h₃ => ?_) (hs m i) (hs m j) (hs m k)
    -- the region on the sides `s₁, s₂, s₃` is in the table, so it has a point
    classical
    obtain ⟨p, hp⟩ := q {i, j, k}
      (Finset.univ.filter fun l => (l = i ∧ s₁ = -1) ∨ (l = j ∧ s₂ = -1) ∨ (l = k ∧ s₃ = -1)) hall
    have one {s : ℝ} (h : s ^ 2 = 1) : s = 1 ∨ s = -1 := by
      have e : (s - 1) * (s + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 e with e | e
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have pi := hp i (by simp); have pj := hp j (by simp); have pk := hp k (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hij, hij.symm, hjk, hjk.symm, hik, hik.symm,
      false_and, or_false, false_or] at pi pj pk
    refine ⟨p, ?_, ?_, ?_⟩
    · rcases one h₁ with rfl | rfl <;> norm_num at pi <;> linarith
    · rcases one h₂ with rfl | rfl <;> norm_num at pj <;> linarith
    · rcases one h₃ with rfl | rfl <;> norm_num at pk <;> linarith

end CircleCount
