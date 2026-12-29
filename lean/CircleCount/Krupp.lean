import CircleCount.Angles

/-!
# The angle inequality for three circles with all eight kinds of regions

Three pairwise crossing circles without a common point cut the plane into regions of at most eight kinds (inside or
outside each circle).  `Angles.lean` shows: if one kind does not occur, the determinant `det` of the three circles is
negative and the three angles of that kind have a sum less than `π`.

Here is the other case, Lemma 7.1 (a) of the paper:

* `missing_of_det_neg`: if the determinant is negative, one of the eight kinds does not occur;
* `det_pos_of_regions`: so if all eight kinds occur, the determinant is positive;
* `krupp_sum`: if the determinant is positive, the three angles of each of the eight kinds have a sum greater than `π`
  (they are the angles of a triangle on a sphere).

The first statement follows from one polynomial identity (`polar_real`): a certain combination of the equations of the
three circles is the equation of a circle with a negative squared radius, so it has the same sign at all points
(`polar_pos`).  At a crossing of two of the circles only the term of the third circle is left; this gives the side of
the third circle on which the crossing lies, and a point on the three opposite sides would give the combination the
wrong sign.  In the Lorentz model of the paper the combination is a vertex of the triangle in the plane `E` that is
orthogonal to the three planes (proof of Lemma 7.1 (b)): the point in which the line of intersection of the second
and the third plane meets `E`.  It is a point of the hyperbolic space, so its product with all points of the sphere
has one sign.
-/

namespace CircleCount
open Real

/-! ## From cosines to angles -/

/-- The condition on the cosines that holds for the angles of a triangle on the sphere. -/
theorem sum_gt_pi {a b c : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hc : c ^ 2 < 1)
    (hdet : 0 < 1 - a ^ 2 - b ^ 2 - c ^ 2 - 2 * a * b * c) : π < arccos a + arccos b + arccos c := by
  have bd {x : ℝ} (h : x ^ 2 < 1) : cos (arccos x) = x ∧ 0 < arccos x ∧ arccos x < π := by
    obtain ⟨l, r⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 h)
    exact ⟨cos_arccos l.le r.le, arccos_pos.2 r, lt_of_le_of_ne (arccos_le_pi x) fun e => by
      rw [arccos_eq_pi] at e; linarith⟩
  obtain ⟨ea, a0, -⟩ := bd ha; obtain ⟨eb, b0, b1⟩ := bd hb; obtain ⟨ec, c0, c1⟩ := bd hc
  have sb := sin_pos_of_pos_of_lt_pi b0 b1
  have sc := sin_pos_of_pos_of_lt_pi c0 c1
  have tb := sin_sq (arccos b); have tc := sin_sq (arccos c)
  rw [eb] at tb; rw [ec] at tc
  -- `a < -cos (B + C)`
  have h : (a + b * c) ^ 2 < (sin (arccos b) * sin (arccos c)) ^ 2 := by rw [mul_pow, tb, tc]; nlinarith
  have k : cos (arccos a) < cos (π - (arccos b + arccos c)) := by
    rw [cos_pi_sub, cos_add, ea, eb, ec]
    linarith [(abs_lt_of_sq_lt_sq' h (mul_pos sb sc).le).2]
  by_contra hle
  have := cos_le_cos_of_nonneg_of_le_pi a0.le (by linarith : π - (arccos b + arccos c) ≤ π)
    (by linarith : arccos a ≤ π - (arccos b + arccos c))
  linarith

/-! ## A polynomial identity -/

/-- key identity 3: with the cofactors `A`, `B`, `Γ` of the first row of the matrix of inner products as
coefficients, the equations of the three circles add up to the equation of a circle whose squared radius is
`A` times the determinant (times a positive number). -/
theorem polar_real {x₁ y₁ x₂ y₂ x₃ y₃ p q R₁ R₂ R₃ : ℝ} (G H K : ℝ)
    (hG : G = (R₁ + R₂ - ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) / 2)
    (hH : H = (R₁ + R₃ - ((x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2)) / 2)
    (hK : K = (R₂ + R₃ - ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2)) / 2) (A B Γ : ℝ)
    (hA : A = R₂ * R₃ - K ^ 2) (hB : B = H * K - G * R₃) (hΓ : Γ = G * K - H * R₂) :
    (A + B + Γ) * (A * ((p - x₁) ^ 2 + (q - y₁) ^ 2 - R₁) + B * ((p - x₂) ^ 2 + (q - y₂) ^ 2 - R₂) +
        Γ * ((p - x₃) ^ 2 + (q - y₃) ^ 2 - R₃)) =
      ((A + B + Γ) * p - (A * x₁ + B * x₂ + Γ * x₃)) ^ 2 +
        ((A + B + Γ) * q - (A * y₁ + B * y₂ + Γ * y₃)) ^ 2 -
        A * (R₁ * R₂ * R₃ + 2 * G * H * K - R₁ * K ^ 2 - R₂ * H ^ 2 - R₃ * G ^ 2) := by
  -- the square of the combination in the Lorentz model
  have e : A ^ 2 * R₁ + B ^ 2 * R₂ + Γ ^ 2 * R₃ + 2 * A * B * G + 2 * A * Γ * H + 2 * B * Γ * K =
      A * (R₁ * R₂ * R₃ + 2 * G * H * K - R₁ * K ^ 2 - R₂ * H ^ 2 - R₃ * G ^ 2) := by
    rw [hA, hB, hΓ]; ring
  linear_combination (-1) * e + 2 * A * B * hG + 2 * A * Γ * hH + 2 * B * Γ * hK

namespace Circle

/-- If the determinant is negative, a combination of the equations of the three circles has the same sign at
all points of the plane (`α` carries the sign). -/
theorem polar_pos {C D E : Circle} (hDE : D.Crossing E) (hdet : C.det D E < 0) :
    ∃ α A B Γ : ℝ, ∀ p, 0 < α * (A * C.pow p + B * D.pow p + Γ * E.pow p) := by
  obtain ⟨A, hA⟩ : ∃ A, A = D.radius ^ 2 * E.radius ^ 2 - D.gram E ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = C.gram E * D.gram E - C.gram D * E.radius ^ 2 := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = C.gram D * D.gram E - C.gram E * D.radius ^ 2 := ⟨_, rfl⟩
  have A0 : 0 < A := hA ▸ sub_pos.2 hDE
  refine ⟨A + B + Γ, A, B, Γ, fun p => ?_⟩
  have := polar_real (x₁ := C.centre 0) (y₁ := C.centre 1) (x₂ := D.centre 0) (y₂ := D.centre 1)
    (x₃ := E.centre 0) (y₃ := E.centre 1) (p := p 0) (q := p 1) (R₁ := C.radius ^ 2) (R₂ := D.radius ^ 2)
    (R₃ := E.radius ^ 2) (C.gram D) (C.gram E) (D.gram E) (by rw [gram, gap]) (by rw [gram, gap])
    (by rw [gram, gap]) A B Γ hA hB hΓ
  rw [pow, pow, pow, this]
  have d : 0 < A * -(C.radius ^ 2 * D.radius ^ 2 * E.radius ^ 2 + 2 * C.gram D * C.gram E * D.gram E -
      C.radius ^ 2 * D.gram E ^ 2 - D.radius ^ 2 * C.gram E ^ 2 - E.radius ^ 2 * C.gram D ^ 2) :=
    mul_pos A0 (neg_pos.2 hdet)
  linarith [sq_nonneg ((A + B + Γ) * p 0 - (A * C.centre 0 + B * D.centre 0 + Γ * E.centre 0)),
    sq_nonneg ((A + B + Γ) * p 1 - (A * C.centre 1 + B * D.centre 1 + Γ * E.centre 1))]

/-- If the determinant of three pairwise crossing circles is negative, one of the eight kinds of regions does not
occur.  A side of a circle is given by a sign: `1` for outside, `-1` for inside. -/
theorem missing_of_det_neg {C D E : Circle} (hCD : C.Crossing D) (hCE : C.Crossing E) (hDE : D.Crossing E)
    (hdet : C.det D E < 0) : ∃ s₁ s₂ s₃ : ℝ, s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧ s₃ ^ 2 = 1 ∧
      ∀ p, 0 < s₁ * C.pow p → 0 < s₂ * D.pow p → ¬ 0 < s₃ * E.pow p := by
  -- a crossing of each pair
  obtain ⟨a₁, -, a₁D, a₁E, -⟩ := hDE.points
  obtain ⟨a₂, -, a₂C, a₂E, -⟩ := hCE.points
  obtain ⟨a₃, -, a₃C, a₃D, -⟩ := hCD.points
  obtain ⟨α, A, B, Γ, pos⟩ := polar_pos hDE hdet
  have h₁ := pos a₁; have h₂ := pos a₂; have h₃ := pos a₃
  rw [a₁D, a₁E, mul_zero, mul_zero, add_zero, add_zero, ← mul_assoc] at h₁
  rw [a₂C, a₂E, mul_zero, mul_zero, add_zero, zero_add, ← mul_assoc] at h₂
  rw [a₃C, a₃D, mul_zero, mul_zero, zero_add, zero_add, ← mul_assoc] at h₃
  -- the side of a number that is not zero
  have sgn {u x : ℝ} (hx : 0 < u * x) : ∃ s : ℝ, s ^ 2 = 1 ∧ s * x < 0 := by
    have hx : x ≠ 0 := by rintro rfl; simp at hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  -- a point on the other side
  have opp {s x c : ℝ} (hs : s ^ 2 = 1) (hc : s * c < 0) (hx : 0 < s * x) : x * c < 0 := by
    have := mul_neg_of_pos_of_neg hx hc
    calc x * c = s ^ 2 * (x * c) := by rw [hs, one_mul]
      _ = s * x * (s * c) := by ring
      _ < 0 := this
  have neg {u x c : ℝ} (h : 0 < u * c) (hx : x * c < 0) : u * x < 0 := by
    have hc : c ≠ 0 := by rintro rfl; simp at h
    have h' := mul_neg_of_pos_of_neg h hx
    refine neg_of_mul_neg_right (a := c ^ 2) ?_ (by positivity)
    calc c ^ 2 * (u * x) = u * c * (x * c) := by ring
      _ < 0 := h'
  obtain ⟨s₁, hs₁, k₁⟩ := sgn h₁
  obtain ⟨s₂, hs₂, k₂⟩ := sgn h₂
  obtain ⟨s₃, hs₃, k₃⟩ := sgn h₃
  refine ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, fun p p₁ p₂ p₃ => ?_⟩
  have q₁ := neg h₁ (opp hs₁ k₁ p₁)
  have q₂ := neg h₂ (opp hs₂ k₂ p₂)
  have q₃ := neg h₃ (opp hs₃ k₃ p₃)
  linarith [pos p]

/-- If all eight kinds of regions of three pairwise crossing circles occur, their determinant is positive. -/
theorem det_pos_of_regions {C D E : Circle} (hCD : C.Crossing D) (hCE : C.Crossing E) (hDE : D.Crossing E)
    (hno : ∀ p, C.pow p = 0 → D.pow p = 0 → E.pow p ≠ 0)
    (hall : ∀ s₁ s₂ s₃ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 → s₃ ^ 2 = 1 →
      ∃ p, 0 < s₁ * C.pow p ∧ 0 < s₂ * D.pow p ∧ 0 < s₃ * E.pow p) : 0 < C.det D E := by
  rcases lt_trichotomy (C.det D E) 0 with h | h | h
  · obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, hm⟩ := missing_of_det_neg hCD hCE hDE h
    obtain ⟨p, a, b, c⟩ := hall s₁ s₂ s₃ h₁ h₂ h₃
    exact absurd c (hm p a b)
  · -- a crossing of `C` and `D` would lie on `E`
    obtain ⟨a, b, aC, aD, bC, bD, hab⟩ := hCD.points
    have e := hab E
    rw [h, mul_zero, mul_assoc] at e
    rcases mul_eq_zero.1 e with e | e
    · exact absurd e hCD.gap_pos.ne'
    · rcases mul_eq_zero.1 e with e | e
      · exact absurd e (hno a aC aD)
      · exact absurd e (hno b bC bD)
  · exact h

/-- **The angle inequality for a positive determinant.**  For each of the eight combinations of sides
(`1` for outside, `-1` for inside) the three angles have a sum `> π`. -/
theorem krupp_sum {C D E : Circle} (hCD : C.Crossing D) (hCE : C.Crossing E) (hDE : D.Crossing E)
    (hdet : 0 < C.det D E) {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    π < arccos (s₁ * s₂ * C.cosLens D) + arccos (s₁ * s₃ * C.cosLens E) + arccos (s₂ * s₃ * D.cosLens E) := by
  have rC := C.radius_pos; have rD := D.radius_pos; have rE := E.radius_pos
  have q {s t x : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (hx : x ^ 2 < 1) : (s * t * x) ^ 2 < 1 := by
    rw [mul_pow, mul_pow, hs, ht]; linarith
  have := sum_gt_pi (q hs₂ hs₃ hDE.cosLens_sq) (q hs₁ hs₃ hCE.cosLens_sq) (q hs₁ hs₂ hCD.cosLens_sq) ?_
  · linarith
  · refine pos_of_mul_pos_right (a := C.radius ^ 2 * D.radius ^ 2 * E.radius ^ 2) ?_ (by positivity)
    refine lt_of_lt_of_eq hdet ?_
    rw [det, gram_eq, gram_eq, gram_eq]
    simp only [mul_pow, hs₁, hs₂, hs₃]
    linear_combination 2 * C.radius ^ 2 * D.radius ^ 2 * E.radius ^ 2 * C.cosLens D * C.cosLens E * D.cosLens E *
      (hs₁ + s₁ ^ 2 * hs₂ + s₁ ^ 2 * s₂ ^ 2 * hs₃)

/-- **The angle inequality for three circles with all eight kinds of regions** (a Krupp triple). -/
theorem angle_sum_gt {C D E : Circle} (hCD : C.Crossing D) (hCE : C.Crossing E) (hDE : D.Crossing E)
    (hno : ∀ p, C.pow p = 0 → D.pow p = 0 → E.pow p ≠ 0)
    (hall : ∀ s₁ s₂ s₃ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 → s₃ ^ 2 = 1 →
      ∃ p, 0 < s₁ * C.pow p ∧ 0 < s₂ * D.pow p ∧ 0 < s₃ * E.pow p)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    π < arccos (s₁ * s₂ * C.cosLens D) + arccos (s₁ * s₃ * C.cosLens E) + arccos (s₂ * s₃ * D.cosLens E) :=
  krupp_sum hCD hCE hDE (det_pos_of_regions hCD hCE hDE hno hall) hs₁ hs₂ hs₃

end Circle

end CircleCount
