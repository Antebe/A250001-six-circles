import CircleCount.Angles

/-!
# The four arrangements of five curves that cannot be drawn with circles

Of the 984 connected arrangements of five closed curves on the sphere, four cannot be drawn with circles
(Felsner and Scheucher).  Their numbers in our list are 331, 356, 487 and 648.

An arrangement is described here by the table of its regions.  A region is named by the set of circles that contain
it: `{0, 2}` is inside the circles 0 and 2 and outside 1, 3 and 4.  On the sphere the two sides of a circle
have equal rights, so a table may be changed by exchanging inside and outside for some of the circles.

The tables were computed from the codes in the appendix of the paper.  That the table belongs to the code
is not part of the theorems.  The theorems say that no five circles have such a table.
-/

namespace CircleCount
open Real CircleCount.Circle

/-- The regions of a drawing: for each point outside the curves, the set of the circles around it. -/
def Arrangement.regions {n : ℕ} (A : Arrangement n) : Set (Finset (Fin n)) :=
  {s | ∃ p, (∀ i, p ∉ (A.circle i).curve) ∧ ∀ i, i ∈ s ↔ p ∈ (A.circle i).disc}

/-- A table of regions; two regions with the same name are written once. -/
abbrev Table := Finset (Finset (Fin 5))

/-- Some five circles have exactly the regions of `T`, after inside and outside were exchanged for the circles in `f`. -/
def Drawable (T : Table) : Prop :=
  ∃ (A : Arrangement 5) (f : Finset (Fin 5)), ∀ s, s ∈ A.regions ↔ symmDiff s f ∈ T

def table331 : Table :=
  {∅, {1}, {1, 2}, {1, 2, 3}, {0}, {0, 2}, {0, 2, 4}, {0, 2, 3}, {0, 1}, {0, 1, 4}, {0, 1, 3}, {0, 1, 3, 4},
    {0, 1, 2}, {0, 1, 2, 4}, {0, 1, 2, 3}}

def table356 : Table :=
  {∅, {1}, {1, 2}, {1, 2, 3}, {0}, {0, 2}, {0, 2, 4}, {0, 1}, {0, 1, 4}, {0, 1, 3}, {0, 1, 3, 4},
    {0, 1, 2}, {0, 1, 2, 4}, {0, 1, 2, 3}}

def table487 : Table :=
  {∅, {1}, {1, 2}, {1, 2, 3}, {0}, {0, 3}, {0, 3, 4}, {0, 2}, {0, 2, 4}, {0, 2, 3}, {0, 2, 3, 4}, {0, 1},
    {0, 1, 3}, {0, 1, 3, 4}, {0, 1, 2}, {0, 1, 2, 3}}

def table648 : Table :=
  {∅, {1}, {1, 2}, {1, 2, 4}, {1, 2, 3}, {0}, {0, 3}, {0, 2}, {0, 2, 4}, {0, 1}, {0, 1, 4}, {0, 1, 3},
    {0, 1, 3, 4}, {0, 1, 2}, {0, 1, 2, 4}, {0, 1, 2, 3}}

/-! ## From a table to angles -/

/-- In `T` all four kinds of regions of the circles `i` and `j` occur. -/
def Cross (T : Table) (i j : Fin 5) : Prop := ∀ u ⊆ ({i, j} : Finset (Fin 5)), ∃ t ∈ T, t ∩ {i, j} = u

/-- In `T` no region lies inside exactly the circles `m` among `i, j, k`. -/
def Missing (T : Table) (i j k : Fin 5) (m : Finset (Fin 5)) : Prop := ∀ t ∈ T, t ∩ {i, j, k} ≠ m

instance (T i j) : Decidable (Cross T i j) := by unfold Cross; infer_instance
instance (T i j k m) : Decidable (Missing T i j k m) := by unfold Missing; infer_instance

/-- the angle of a region at the crossings of `i`, `j`: `x` for equal sides, `π - x` for different sides -/
noncomputable def side (m : Finset (Fin 5)) (i j : Fin 5) (x : ℝ) : ℝ := if i ∈ m ↔ j ∈ m then x else π - x

/-- Close to every point there are points outside all curves. -/
theorem Arrangement.dense {n : ℕ} (A : Arrangement n) : Dense (⋂ i, (A.circle i).curveᶜ) :=
  dense_iInter_of_isOpen (fun _ => Metric.isClosed_sphere.isOpen_compl) fun i =>
    interior_eq_empty_iff_dense_compl.1 (interior_sphere _ (A.circle i).radius_pos.ne')

theorem Circle.continuous_pow (C : Circle) : Continuous C.pow := by unfold Circle.pow; fun_prop

/-- What a drawing of a table gives: an angle in `(0, π)` for any two circles that cross, and one inequality for each
missing region. -/
theorem angles {T : Table} (h : Drawable T) : ∃ θ : Fin 5 → Fin 5 → ℝ,
    (∀ i j, i ≠ j → Cross T i j → 0 < θ i j ∧ θ i j < π) ∧
    ∀ i j k m, i ≠ j → j ≠ k → i ≠ k → Cross T i j → Cross T i k → Cross T j k →
      m ⊆ {i, j, k} → Missing T i j k m →
      side m i j (θ i j) + side m i k (θ i k) + side m j k (θ j k) < π := by
  obtain ⟨A, f, hA⟩ := h
  -- a region of the table gives a point outside the curves
  have pt (t) (ht : t ∈ T) : ∃ p, ∀ i, if i ∈ symmDiff t f then (A.circle i).pow p < 0 else 0 < (A.circle i).pow p := by
    obtain ⟨p, hp, hs⟩ := (hA (symmDiff t f)).2 (by rwa [symmDiff_symmDiff_cancel_right])
    refine ⟨p, fun i => ?_⟩
    split_ifs with hi
    · exact mem_disc.1 ((hs i).1 hi)
    · exact lt_of_le_of_ne (not_lt.1 fun h => hi ((hs i).2 (mem_disc.2 h))) fun h => hp i (mem_curve.2 h.symm)
  -- circles that cross in the table cross in the drawing
  have cr {i j} (hij : i ≠ j) (h : Cross T i j) : (A.circle i).Crossing (A.circle j) := by
    -- a point on given sides of both circles
    have q (v : Finset (Fin 5)) : ∃ p, (if i ∈ v then (A.circle i).pow p < 0 else 0 < (A.circle i).pow p) ∧
        if j ∈ v then (A.circle j).pow p < 0 else 0 < (A.circle j).pow p := by
      obtain ⟨t, ht, e⟩ := h (symmDiff v f ∩ {i, j}) Finset.inter_subset_right
      have k {l} (hl : l ∈ ({i, j} : Finset (Fin 5))) : l ∈ symmDiff t f ↔ l ∈ v := by
        have := Finset.ext_iff.1 e l
        simp only [Finset.mem_inter, hl, and_true, Finset.mem_symmDiff] at this ⊢
        tauto
      obtain ⟨p, hp⟩ := pt t ht
      exact ⟨p, by simpa only [k (Finset.mem_insert_self i _)] using hp i,
        by simpa only [k (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))] using hp j⟩
    refine crossing_of_regions ?_ ?_ ?_
    · simpa using q {i, j}
    · simpa [hij.symm] using q {i}
    · simpa [hij] using q {j}
  -- the sign of the outer side of circle `i` in the table
  let σ (i : Fin 5) : ℝ := if i ∈ f then -1 else 1
  have hσ i : σ i ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  have sq {i j x} (hx : x ^ 2 < 1) : (σ i * σ j * x) ^ 2 < 1 := by rw [mul_pow, mul_pow, hσ, hσ]; linarith
  refine ⟨fun i j => arccos (σ i * σ j * (A.circle i).cosLens (A.circle j)), fun i j hij h => ?_,
    fun i j k m hij hjk hik cij cik cjk sub hm => ?_⟩
  · obtain ⟨l, r⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (sq (i := i) (j := j) (cr hij h).cosLens_sq))
    exact ⟨arccos_pos.2 r, lt_of_le_of_ne (arccos_le_pi _) fun e => by rw [arccos_eq_pi] at e; linarith⟩
  -- the sides of the missing region
  let s (i : Fin 5) : ℝ := if i ∈ m then -σ i else σ i
  have hs i : s i ^ 2 = 1 := by simp only [s]; split_ifs <;> simp [hσ]
  have ang (i j : Fin 5) (x : ℝ) : side m i j (arccos (σ i * σ j * x)) = arccos (s i * s j * x) := by
    by_cases hi : i ∈ m <;> by_cases hj : j ∈ m <;> simp [side, s, hi, hj, arccos_neg]
  simp only [ang]
  refine angle_sum (cr hij cij) (cr hik cik) (cr hjk cjk) (fun p h₁ h₂ h₃ => ?_) (hs i) (hs j) (hs k)
    fun p h₁ h₂ h₃ => ?_
  · exact Set.eq_empty_iff_forall_notMem.1 (A.simple i j k hij hjk hik) p
      ⟨⟨mem_curve.2 h₁, mem_curve.2 h₂⟩, mem_curve.2 h₃⟩
  -- a point in the region could be moved away from the other curves, and the region would be in the table
  have op i : IsOpen {p | 0 < s i * (A.circle i).pow p} :=
    isOpen_lt continuous_const (continuous_const.mul (A.circle i).continuous_pow)
  obtain ⟨q, ⟨⟨q₁, q₂⟩, q₃⟩, hq⟩ := A.dense.inter_open_nonempty _ (((op i).inter (op j)).inter (op k)) ⟨p, ⟨h₁, h₂⟩, h₃⟩
  rw [Set.mem_iInter] at hq
  classical
  let r : Finset (Fin 5) := Finset.univ.filter fun i => q ∈ (A.circle i).disc
  have hr : symmDiff r f ∈ T := (hA r).1 ⟨q, hq, by simp [r]⟩
  have mem {l} (hl : 0 < s l * (A.circle l).pow q) : l ∈ symmDiff r f ↔ l ∈ m := by
    have : l ∈ r ↔ (A.circle l).pow q < 0 := by simp [r, mem_disc]
    rw [Finset.mem_symmDiff, this]
    by_cases h : l ∈ m <;> by_cases h' : l ∈ f <;> simp [s, σ, h, h'] at hl ⊢ <;> linarith
  refine hm _ hr (Finset.ext fun l => ?_)
  rw [Finset.mem_inter]
  refine ⟨fun ⟨a, b⟩ => ?_, fun a => ⟨?_, sub a⟩⟩ <;>
    [skip; have b := sub a] <;> simp only [Finset.mem_insert, Finset.mem_singleton] at b <;>
    rcases b with rfl | rfl | rfl
  exacts [(mem q₁).1 a, (mem q₂).1 a, (mem q₃).1 a, (mem q₁).2 a, (mem q₂).2 a, (mem q₃).2 a]

/-! ## The four theorems

In each case four missing regions give four inequalities for the angles of the circles `0, 1, 2, 3, 4`.  In their sum
the angles of the circle `2` cancel, and what is left is false because every angle is between `0` and `π`.
For example, for number 331, with `θ i j` for the angle of the circles `i` and `j`:

    region {2} of 0, 1, 2:           θ 0 1 + (π - θ 0 2) + (π - θ 1 2) < π
    region {3} of 0, 2, 3:           θ 0 2 + (π - θ 0 3) + (π - θ 2 3) < π
    region {4} of 1, 2, 4:           θ 1 2 + (π - θ 1 4) + (π - θ 2 4) < π
    region {2, 3, 4} of 2, 3, 4:     θ 2 3 + θ 2 4 + θ 3 4 < π
    sum:                             θ 0 1 + θ 3 4 + (π - θ 0 3) + (π - θ 1 4) < 0
-/

/-- No five circles have the arrangement 331. -/
theorem not_drawable_331 : ¬ Drawable table331 := fun h => by
  obtain ⟨θ, bound, missing⟩ := angles h
  have h₁ := missing 0 1 2 {2} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := missing 0 2 3 {3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := missing 1 2 4 {4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := missing 2 3 4 {2, 3, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [side] at h₁ h₂ h₃ h₄
  linarith [bound 0 1 (by decide) (by decide), bound 0 3 (by decide) (by decide), bound 1 4 (by decide) (by decide),
    bound 3 4 (by decide) (by decide)]

/-- No five circles have the arrangement 356. -/
theorem not_drawable_356 : ¬ Drawable table356 := fun h => by
  obtain ⟨θ, bound, missing⟩ := angles h
  have h₁ := missing 0 1 2 {2} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := missing 0 2 3 {3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := missing 1 2 4 {4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := missing 2 3 4 {2, 3, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [side] at h₁ h₂ h₃ h₄
  linarith [bound 0 1 (by decide) (by decide), bound 0 3 (by decide) (by decide), bound 1 4 (by decide) (by decide),
    bound 3 4 (by decide) (by decide)]

/-- No five circles have the arrangement 487. -/
theorem not_drawable_487 : ¬ Drawable table487 := fun h => by
  obtain ⟨θ, bound, missing⟩ := angles h
  have h₁ := missing 0 1 2 {2} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := missing 0 2 3 {3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := missing 1 2 4 {1, 2, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := missing 2 3 4 {4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [side] at h₁ h₂ h₃ h₄
  linarith [bound 0 1 (by decide) (by decide), bound 0 3 (by decide) (by decide), bound 1 4 (by decide) (by decide),
    bound 3 4 (by decide) (by decide)]

/-- No five circles have the arrangement 648. -/
theorem not_drawable_648 : ¬ Drawable table648 := fun h => by
  obtain ⟨θ, bound, missing⟩ := angles h
  have h₁ := missing 0 1 2 {2} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := missing 0 2 3 {3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := missing 1 2 4 {4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := missing 2 3 4 {2, 3, 4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [side] at h₁ h₂ h₃ h₄
  linarith [bound 0 1 (by decide) (by decide), bound 0 3 (by decide) (by decide), bound 1 4 (by decide) (by decide),
    bound 3 4 (by decide) (by decide)]

/-! ## A test of the definition -/

/-- `Drawable` is not always false: five circles with a common centre. -/
theorem drawable_concentric : Drawable {∅, {4}, {3, 4}, {2, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}} := by
  refine ⟨concentric 5, ∅, fun s => ?_⟩
  rw [← Finset.bot_eq_empty, symmDiff_bot]
  constructor
  · -- a point inside a circle is inside all larger ones
    rintro ⟨p, -, hs⟩
    have up : ∀ s : Finset (Fin 5), (∀ i j, i ≤ j → i ∈ s → j ∈ s) →
        s ∈ ({∅, {4}, {3, 4}, {2, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}} : Table) := by decide
    refine up s fun i j hij hi => (hs j).2 ?_
    have h : dist p 0 < (i : ℝ) + 1 := (hs i).1 hi
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact (by linarith : dist p 0 < (j : ℝ) + 1)
  · -- the point with the distance `k + 1/2` from the centre
    intro h
    obtain ⟨k, hk⟩ : ∃ k : Fin 6, ∀ i : Fin 5, i ∈ s ↔ k.val ≤ i.val := by revert s; decide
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

end CircleCount
