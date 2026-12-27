import CircleCount.Statement

/-!
# The angle lemma for three circles

Two crossing circles `C`, `D` form a lens `C.disc ∩ D.disc`; `lens C D` is its angle, between `0` and `π`.
A region that is inside one of the circles and outside the other has the angle `π - lens C D` there.

Three pairwise crossing circles cut the plane into at most eight kinds of regions (inside or outside each circle).
**`angle_sum`**: if one of the eight kinds does not occur, its three angles have a sum less than `π`.
This is Lemma 7.1 (b) of the paper.  There it is read off from a triangle in the hyperbolic plane; here it follows
from two polynomial identities (`product_real`, `cofactor_real`) and the monotonicity of the cosine.
-/

namespace CircleCount
open Real

/-! ## Two polynomial identities -/

/-- key identity 1, in coordinates with the centre of the first circle as origin -/
theorem points_real {x y R₁ R₂ G w : ℝ} (hN : 0 < x ^ 2 + y ^ 2) (hG : G = (R₁ + R₂ - (x ^ 2 + y ^ 2)) / 2)
    (hw : w ^ 2 = R₁ * R₂ - G ^ 2) (t h : ℝ) (ht : t = (R₁ - G) / (x ^ 2 + y ^ 2)) (hh : h = w / (x ^ 2 + y ^ 2)) :
    (t * x - h * y) ^ 2 + (t * y + h * x) ^ 2 = R₁ ∧
    (t * x - h * y - x) ^ 2 + (t * y + h * x - y) ^ 2 = R₂ := by
  have e : (t ^ 2 + h ^ 2) * (x ^ 2 + y ^ 2) = R₁ := by
    rw [ht, hh]; field_simp; rw [hw]; rw [hG]; ring
  have e' : t * (x ^ 2 + y ^ 2) = R₁ - G := by rw [ht]; field_simp
  constructor
  · linear_combination e
  · linear_combination e - 2 * e' + 2 * hG

theorem product_real {x y R₁ R₂ R₃ G w u v : ℝ} (hN : 0 < x ^ 2 + y ^ 2) (hG : G = (R₁ + R₂ - (x ^ 2 + y ^ 2)) / 2)
    (hw : w ^ 2 = R₁ * R₂ - G ^ 2) (t h : ℝ) (ht : t = (R₁ - G) / (x ^ 2 + y ^ 2)) (hh : h = w / (x ^ 2 + y ^ 2))
    (H K : ℝ) (hH : H = (R₁ + R₃ - (u ^ 2 + v ^ 2)) / 2) (hK : K = (R₂ + R₃ - ((x - u) ^ 2 + (y - v) ^ 2)) / 2) :
    (x ^ 2 + y ^ 2) * ((t * x - h * y - u) ^ 2 + (t * y + h * x - v) ^ 2 - R₃) *
      ((t * x + h * y - u) ^ 2 + (t * y - h * x - v) ^ 2 - R₃) =
    -4 * (R₁ * R₂ * R₃ + 2 * G * H * K - R₁ * K ^ 2 - R₂ * H ^ 2 - R₃ * G ^ 2) := by
  have e : (t ^ 2 + h ^ 2) * (x ^ 2 + y ^ 2) = R₁ := by
    rw [ht, hh]; field_simp; rw [hw]; rw [hG]; ring
  have e' : t * (x ^ 2 + y ^ 2) = R₁ - G := by rw [ht]; field_simp
  have e'' : h ^ 2 * (x ^ 2 + y ^ 2) ^ 2 = R₁ * R₂ - G ^ 2 := by rw [← hw, hh]; field_simp
  have p₁ : (t * x - h * y - u) ^ 2 + (t * y + h * x - v) ^ 2 - R₃ =
      R₁ + u ^ 2 + v ^ 2 - R₃ - 2 * t * (x * u + y * v) - 2 * h * (x * v - y * u) := by linear_combination e
  have p₂ : (t * x + h * y - u) ^ 2 + (t * y - h * x - v) ^ 2 - R₃ =
      R₁ + u ^ 2 + v ^ 2 - R₃ - 2 * t * (x * u + y * v) + 2 * h * (x * v - y * u) := by linear_combination e
  rw [p₁, p₂]
  have hR : R₂ = 2 * G - R₁ + (x ^ 2 + y ^ 2) := by linear_combination -2 * hG
  refine mul_left_cancel₀ hN.ne' ?_
  have : t = (R₁ - G) / (x ^ 2 + y ^ 2) := ht
  have q : (x ^ 2 + y ^ 2) * ((x ^ 2 + y ^ 2) *
      (R₁ + u ^ 2 + v ^ 2 - R₃ - 2 * t * (x * u + y * v) - 2 * h * (x * v - y * u)) *
      (R₁ + u ^ 2 + v ^ 2 - R₃ - 2 * t * (x * u + y * v) + 2 * h * (x * v - y * u))) =
      ((x ^ 2 + y ^ 2) * (R₁ + u ^ 2 + v ^ 2 - R₃) - 2 * (R₁ - G) * (x * u + y * v)) ^ 2
        - 4 * (R₁ * R₂ - G ^ 2) * (x * v - y * u) ^ 2 := by
    rw [← e'', ← e']; ring
  rw [q, hH, hK, hR]; ring

/-- key identity 2: `a` is the origin -/
theorem cofactor_real {x₁ y₁ x₂ y₂ x₃ y₃ p q R₁ R₂ R₃ : ℝ} (h₁ : x₁ ^ 2 + y₁ ^ 2 = R₁) (h₂ : x₂ ^ 2 + y₂ ^ 2 = R₂)
    (h₃ : (p - x₁) ^ 2 + (q - y₁) ^ 2 = R₁) (h₄ : (p - x₃) ^ 2 + (q - y₃) ^ 2 = R₃) (G H K : ℝ)
    (hG : G = (R₁ + R₂ - ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) / 2)
    (hH : H = (R₁ + R₃ - ((x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2)) / 2)
    (hK : K = (R₂ + R₃ - ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2)) / 2) :
    4 * (R₁ * R₂ * R₃ + 2 * G * H * K - R₁ * K ^ 2 - R₂ * H ^ 2 - R₃ * G ^ 2) * (p ^ 2 + q ^ 2) ^ 2 +
      4 * (p ^ 2 + q ^ 2) * (x₃ ^ 2 + y₃ ^ 2 - R₃) * ((p - x₂) ^ 2 + (q - y₂) ^ 2 - R₂) * (G * H - R₁ * K) =
    R₁ * (x₃ ^ 2 + y₃ ^ 2 - R₃) ^ 2 * ((p - x₂) ^ 2 + (q - y₂) ^ 2 - R₂) ^ 2 := by
  subst hG hH hK h₂ h₄
  rw [← h₁] at h₃ ⊢
  linear_combination (2 * (p * x₃ + q * y₃) - (p ^ 2 + q ^ 2)) *
    ((p ^ 2 + q ^ 2) * (x₂ ^ 2 + y₂ ^ 2) * ((p ^ 2 + q ^ 2) + 2 * (p * x₁ + q * y₁) - 2 * (p * x₃ + q * y₃))
      - 4 * (p ^ 2 + q ^ 2) * (p * x₂ + q * y₂) * (x₁ * x₂ + y₁ * y₂)
      + 4 * (p * x₂ + q * y₂) * ((p * x₂ + q * y₂) * (x₁ * x₃ + y₁ * y₃)
        + (p * x₃ + q * y₃) * (x₁ * x₂ + y₁ * y₂) - (p * x₁ + q * y₁) * (x₂ * x₃ + y₂ * y₃))) * h₃

/-! ## Circles in coordinates -/

namespace Circle

/-- positive outside the circle, zero on it, negative inside -/
def pow (C : Circle) (p : Plane) : ℝ := (p 0 - C.centre 0) ^ 2 + (p 1 - C.centre 1) ^ 2 - C.radius ^ 2

/-- the square of the distance of the centres -/
def gap (C D : Circle) : ℝ := (C.centre 0 - D.centre 0) ^ 2 + (C.centre 1 - D.centre 1) ^ 2

/-- the inner product of the circles in the Lorentz model, times both radii -/
noncomputable def gram (C D : Circle) : ℝ := (C.radius ^ 2 + D.radius ^ 2 - C.gap D) / 2

/-- the cosine of the angle of the lens `C.disc ∩ D.disc` -/
noncomputable def cosLens (C D : Circle) : ℝ := -C.gram D / (C.radius * D.radius)

/-- the angle of the lens `C.disc ∩ D.disc` -/
noncomputable def lens (C D : Circle) : ℝ := arccos (C.cosLens D)

def Crossing (C D : Circle) : Prop := C.gram D ^ 2 < C.radius ^ 2 * D.radius ^ 2

/-- the determinant of the inner products of three circles, times all squared radii -/
noncomputable def det (C D E : Circle) : ℝ := C.radius ^ 2 * D.radius ^ 2 * E.radius ^ 2 +
  2 * C.gram D * C.gram E * D.gram E - C.radius ^ 2 * D.gram E ^ 2 - D.radius ^ 2 * C.gram E ^ 2 -
  E.radius ^ 2 * C.gram D ^ 2

theorem dist_sq (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem mem_curve {C : Circle} {p : Plane} : p ∈ C.curve ↔ C.pow p = 0 := by
  rw [pow, ← dist_sq, sub_eq_zero, sq_eq_sq₀ dist_nonneg C.radius_pos.le]; rfl

theorem mem_disc {C : Circle} {p : Plane} : p ∈ C.disc ↔ C.pow p < 0 := by
  rw [pow, ← dist_sq, sub_neg, sq_lt_sq₀ dist_nonneg C.radius_pos.le]; rfl

theorem gap_comm (C D : Circle) : C.gap D = D.gap C := by simp only [gap]; ring
theorem gram_comm (C D : Circle) : C.gram D = D.gram C := by rw [gram, gram, gap_comm]; ring
theorem cosLens_comm (C D : Circle) : C.cosLens D = D.cosLens C := by rw [cosLens, cosLens, gram_comm, mul_comm C.radius]
theorem Crossing.symm {C D : Circle} (h : C.Crossing D) : D.Crossing C := by
  rw [Crossing, gram_comm, mul_comm]; exact h
theorem det_swap (C D E : Circle) : C.det D E = D.det C E := by rw [det, det, gram_comm D C]; ring

/-- Circles cross if all three kinds of regions exist: inside both, inside the first only, inside the second only. -/
theorem crossing_of_regions {C D : Circle} (h₁ : ∃ p, C.pow p < 0 ∧ D.pow p < 0) (h₂ : ∃ p, C.pow p < 0 ∧ 0 < D.pow p)
    (h₃ : ∃ p, 0 < C.pow p ∧ D.pow p < 0) : C.Crossing D := by
  have out {C : Circle} {p : Plane} (h : 0 < C.pow p) : C.radius < dist p C.centre := by
    rwa [pow, ← dist_sq, sub_pos, sq_lt_sq₀ C.radius_pos.le dist_nonneg] at h
  have ins {C : Circle} {p : Plane} (h : C.pow p < 0) : dist p C.centre < C.radius := mem_disc.2 h
  obtain ⟨p, hp, hp'⟩ := h₁; obtain ⟨q, hq, hq'⟩ := h₂; obtain ⟨r, hr, hr'⟩ := h₃
  have a := dist_triangle_left C.centre D.centre p
  have b := dist_triangle q C.centre D.centre
  have c := dist_triangle_right r C.centre D.centre
  have e : C.gap D = dist C.centre D.centre ^ 2 := (dist_sq _ _).symm
  have hp := ins hp; have hp' := ins hp'; have hq := ins hq; have hq' := out hq'; have hr := out hr; have hr' := ins hr'
  have c' : dist r C.centre ≤ dist r D.centre + dist C.centre D.centre := by
    have := dist_triangle r D.centre C.centre; rwa [dist_comm D.centre] at this
  set d := dist C.centre D.centre
  have d₀ : 0 ≤ d := dist_nonneg
  have := C.radius_pos; have := D.radius_pos
  rw [Crossing, gram, e, ← mul_pow]
  refine sq_lt_sq' ?_ ?_
  · nlinarith [mul_pos (show 0 < C.radius + D.radius - d by linarith) (show 0 < C.radius + D.radius + d by linarith)]
  · nlinarith [mul_pos (show 0 < d + D.radius - C.radius by linarith) (show 0 < d + C.radius - D.radius by linarith)]

theorem Crossing.gap_pos {C D : Circle} (h : C.Crossing D) : 0 < C.gap D := by
  have := C.radius_pos; have := D.radius_pos
  rw [Crossing, ← mul_pow] at h
  have := (abs_lt_of_sq_lt_sq' h (by positivity)).2
  rw [gram] at this
  nlinarith [sq_nonneg (C.radius - D.radius)]

/-- The two crossings of `C` and `D`, and the sign of `det` from the sides of a third circle on which they lie. -/
theorem Crossing.points {C D : Circle} (h : C.Crossing D) : ∃ a b : Plane, C.pow a = 0 ∧ D.pow a = 0 ∧
    C.pow b = 0 ∧ D.pow b = 0 ∧ ∀ E : Circle, C.gap D * E.pow a * E.pow b = -4 * C.det D E := by
  have hN := h.gap_pos
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w ^ 2 = C.radius ^ 2 * D.radius ^ 2 - C.gram D ^ 2 :=
    ⟨_, sq_sqrt (sub_nonneg.2 (le_of_lt h))⟩
  set x := D.centre 0 - C.centre 0 with hx
  set y := D.centre 1 - C.centre 1 with hy
  have e : C.gap D = x ^ 2 + y ^ 2 := by rw [gap, hx, hy]; ring
  rw [e] at hN
  have hG : C.gram D = (C.radius ^ 2 + D.radius ^ 2 - (x ^ 2 + y ^ 2)) / 2 := by rw [gram, e]
  set t := (C.radius ^ 2 - C.gram D) / (x ^ 2 + y ^ 2) with ht
  set k := w / (x ^ 2 + y ^ 2) with hk
  have p₁ := points_real hN hG hw t k ht hk
  have p₂ := points_real hN hG (w := -w) (by rw [neg_sq, hw]) t (-k) ht (by rw [hk, neg_div])
  refine ⟨!₂[C.centre 0 + (t * x - k * y), C.centre 1 + (t * y + k * x)],
    !₂[C.centre 0 + (t * x + k * y), C.centre 1 + (t * y - k * x)], ?_, ?_, ?_, ?_, fun E => ?_⟩
  · simp only [pow, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination p₁.1
  · simp only [pow, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination p₁.2
  · simp only [pow, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination p₂.1
  · simp only [pow, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination p₂.2
  · have := product_real (R₃ := E.radius ^ 2) (u := E.centre 0 - C.centre 0) (v := E.centre 1 - C.centre 1)
      hN hG hw t k ht hk (C.gram E) (D.gram E) (by rw [gram, gap]; ring) (by rw [gram, gap, hx, hy]; ring)
    rw [det, ← this, e]
    simp only [pow, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- `a` on `C`, `D` and `b` on `C`, `E`: the identity between their sides and the cofactor of `det`. -/
theorem cofactor {C D E : Circle} {a b : Plane} (h₁ : C.pow a = 0) (h₂ : D.pow a = 0) (h₃ : C.pow b = 0)
    (h₄ : E.pow b = 0) : 4 * C.det D E * (dist b a ^ 2) ^ 2 +
      4 * dist b a ^ 2 * E.pow a * D.pow b * (C.gram D * C.gram E - C.radius ^ 2 * D.gram E) =
    C.radius ^ 2 * E.pow a ^ 2 * D.pow b ^ 2 := by
  have := cofactor_real (x₁ := C.centre 0 - a 0) (y₁ := C.centre 1 - a 1) (x₂ := D.centre 0 - a 0)
    (y₂ := D.centre 1 - a 1) (x₃ := E.centre 0 - a 0) (y₃ := E.centre 1 - a 1) (p := b 0 - a 0) (q := b 1 - a 1)
    (R₁ := C.radius ^ 2) (R₂ := D.radius ^ 2) (R₃ := E.radius ^ 2) (by rw [pow] at h₁; linear_combination h₁)
    (by rw [pow] at h₂; linear_combination h₂) (by rw [pow] at h₃; linear_combination h₃)
    (by rw [pow] at h₄; linear_combination h₄) (C.gram D) (C.gram E) (D.gram E)
    (by rw [gram, gap]; ring) (by rw [gram, gap]; ring) (by rw [gram, gap]; ring)
  rw [dist_sq, det, pow, pow]
  linear_combination this

/-- At a crossing of `C` and `D` that lies on the side `s₃` of `E`, all four kinds of regions of `C`, `D` meet
that side. -/
theorem Crossing.near {C D E : Circle} (h : C.Crossing D) {a : Plane} (h₁ : C.pow a = 0) (h₂ : D.pow a = 0)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (h₃ : 0 < s₃ * E.pow a) :
    ∃ p, 0 < s₁ * C.pow p ∧ 0 < s₂ * D.pow p ∧ 0 < s₃ * E.pow p := by
  set x₁ := a 0 - C.centre 0 with hx₁
  set y₁ := a 1 - C.centre 1 with hy₁
  set x₂ := a 0 - D.centre 0 with hx₂
  set y₂ := a 1 - D.centre 1 with hy₂
  have e₁ : x₁ ^ 2 + y₁ ^ 2 = C.radius ^ 2 := by rw [pow] at h₁; linear_combination h₁
  have e₂ : x₂ ^ 2 + y₂ ^ 2 = D.radius ^ 2 := by rw [pow] at h₂; linear_combination h₂
  have eG : C.gram D = x₁ * x₂ + y₁ * y₂ := by rw [gram, gap, ← e₁, ← e₂, hx₁, hx₂, hy₁, hy₂]; ring
  have hJ : x₁ * y₂ - x₂ * y₁ ≠ 0 := by
    intro h0; rw [Crossing, eG, ← e₁, ← e₂] at h
    nlinarith [congrArg (· ^ 2) h0]
  -- the direction in which both circles are left to the wanted sides
  set u := (s₁ * y₂ - s₂ * y₁) / (x₁ * y₂ - x₂ * y₁) with hu
  set v := (s₂ * x₁ - s₁ * x₂) / (x₁ * y₂ - x₂ * y₁) with hv
  have d₁ : u * x₁ + v * y₁ = s₁ := by
    rw [hu, hv, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hJ]; ring
  have d₂ : u * x₂ + v * y₂ = s₂ := by
    rw [hu, hv, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hJ]; ring
  let p (t : ℝ) : Plane := !₂[a 0 + t * u, a 1 + t * v]
  have q₁ (t : ℝ) : s₁ * C.pow (p t) = t * (2 + s₁ * t * (u ^ 2 + v ^ 2)) := by
    simp only [p, pow, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination s₁ * e₁ + 2 * t * s₁ * d₁ + 2 * t * hs₁
  have q₂ (t : ℝ) : s₂ * D.pow (p t) = t * (2 + s₂ * t * (u ^ 2 + v ^ 2)) := by
    simp only [p, pow, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination s₂ * e₂ + 2 * t * s₂ * d₂ + 2 * t * hs₂
  have c (f : ℝ → ℝ) (hf : Continuous f) (h0 : 0 < f 0) : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), 0 < f t :=
    (hf.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have c₁ := c (fun t => 2 + s₁ * t * (u ^ 2 + v ^ 2)) (by fun_prop) (by norm_num)
  have c₂ := c (fun t => 2 + s₂ * t * (u ^ 2 + v ^ 2)) (by fun_prop) (by norm_num)
  have c₃ := c (fun t => s₃ * E.pow (p t))
    (by simp only [p, pow, Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop)
    (by simpa [p, pow] using h₃)
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, ht⟩ := (((c₁.and c₂).and c₃).and self_mem_nhdsWithin).exists
  exact ⟨p t, by rw [q₁]; exact mul_pos ht h1, by rw [q₂]; exact mul_pos ht h2, h3⟩

end Circle

/-! ## From cosines to angles -/

/-- The conditions on the cosines that hold for the angles of a triangle in the hyperbolic plane. -/
theorem sum_lt_pi {a b c : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hc : c ^ 2 < 1)
    (hdet : 1 - a ^ 2 - b ^ 2 - c ^ 2 - 2 * a * b * c < 0) (h₁ : 0 < a + b * c) (h₂ : 0 < b + a * c) :
    arccos a + arccos b + arccos c < π := by
  have bd {x : ℝ} (h : x ^ 2 < 1) : cos (arccos x) = x ∧ 0 < arccos x ∧ arccos x < π := by
    obtain ⟨l, r⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 h)
    exact ⟨cos_arccos l.le r.le, arccos_pos.2 r, lt_of_le_of_ne (arccos_le_pi x) fun e => by
      rw [arccos_eq_pi] at e; linarith⟩
  -- `x > -cos (Y + Z)`
  have step {x y z : ℝ} (hx : x ^ 2 < 1) (hy : y ^ 2 < 1) (hz : z ^ 2 < 1) (h : 0 < x + y * z)
      (hd : 1 - x ^ 2 - y ^ 2 - z ^ 2 - 2 * x * y * z < 0) : cos (π - (arccos y + arccos z)) < cos (arccos x) := by
    rw [cos_pi_sub, cos_add, (bd hx).1, (bd hy).1, (bd hz).1]
    have sy := sin_pos_of_pos_of_lt_pi (bd hy).2.1 (bd hy).2.2
    have sz := sin_pos_of_pos_of_lt_pi (bd hz).2.1 (bd hz).2.2
    have ty := sin_sq (arccos y); have tz := sin_sq (arccos z)
    rw [(bd hy).1] at ty; rw [(bd hz).1] at tz
    have : (sin (arccos y) * sin (arccos z)) ^ 2 < (x + y * z) ^ 2 := by rw [mul_pow, ty, tz]; nlinarith
    linarith [(abs_lt_of_sq_lt_sq' this h.le).2]
  have k₁ := step ha hb hc h₁ hdet
  have k₂ := step hb ha hc h₂ (by linarith)
  obtain ⟨-, a0, a1⟩ := bd ha; obtain ⟨-, b0, b1⟩ := bd hb; obtain ⟨-, c0, c1⟩ := bd hc
  have lt {x y : ℝ} (hx : x < π) (h : cos y < cos x) : x < |y| := by
    rw [← cos_abs y] at h
    exact not_le.1 fun l => h.not_ge (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) hx.le l)
  have l₁ := lt a1 k₁
  have l₂ := lt b1 k₂
  rcases abs_cases (π - (arccos b + arccos c)) with ⟨e, -⟩ | ⟨e, -⟩ <;>
    rcases abs_cases (π - (arccos a + arccos c)) with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith

/-! ## The lemma -/

namespace Circle

theorem gram_eq (C D : Circle) : C.gram D = -(C.cosLens D * (C.radius * D.radius)) := by
  have := C.radius_pos; have := D.radius_pos
  rw [cosLens]; field_simp

theorem Crossing.cosLens_sq {C D : Circle} (h : C.Crossing D) : C.cosLens D ^ 2 < 1 := by
  have := C.radius_pos; have := D.radius_pos
  rw [cosLens, div_pow, neg_sq, div_lt_one (by positivity), mul_pow]; exact h

theorem Crossing.lens_pos {C D : Circle} (h : C.Crossing D) : 0 < C.lens D :=
  arccos_pos.2 (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h.cosLens_sq)).2

theorem Crossing.lens_lt {C D : Circle} (h : C.Crossing D) : C.lens D < π := by
  refine lt_of_le_of_ne (arccos_le_pi _) fun e => ?_
  rw [lens, arccos_eq_pi] at e
  linarith [(abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h.cosLens_sq)).1]

/-- **The angle lemma.**  A side of a circle is given by a sign: `1` for outside, `-1` for inside.  If the
region on the sides `s₁, s₂, s₃` of three pairwise crossing circles is missing, its angles have a sum `< π`:
the angle for two circles is that of the lens if the sides are equal, and the other one if they are different. -/
theorem angle_sum {C D E : Circle} (hCD : C.Crossing D) (hCE : C.Crossing E) (hDE : D.Crossing E)
    (hno : ∀ p, C.pow p = 0 → D.pow p = 0 → E.pow p ≠ 0) {s₁ s₂ s₃ : ℝ}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1)
    (hmiss : ∀ p, 0 < s₁ * C.pow p → 0 < s₂ * D.pow p → ¬ 0 < s₃ * E.pow p) :
    arccos (s₁ * s₂ * C.cosLens D) + arccos (s₁ * s₃ * C.cosLens E) + arccos (s₂ * s₃ * D.cosLens E) < π := by
  have rC := C.radius_pos; have rD := D.radius_pos; have rE := E.radius_pos
  have ne {s : ℝ} (h : s ^ 2 = 1) : s ≠ 0 := by rintro rfl; norm_num at h
  -- every crossing lies on the other side of the third circle, since otherwise the region would exist near it
  have hE {p} (h₁ : C.pow p = 0) (h₂ : D.pow p = 0) : s₃ * E.pow p < 0 :=
    lt_of_le_of_ne (not_lt.1 fun h => by
      obtain ⟨q, a, b, c⟩ := hCD.near h₁ h₂ hs₁ hs₂ h; exact hmiss q a b c) (mul_ne_zero (ne hs₃) (hno p h₁ h₂))
  have hD {p} (h₁ : C.pow p = 0) (h₂ : E.pow p = 0) : s₂ * D.pow p < 0 :=
    lt_of_le_of_ne (not_lt.1 fun h => by
      obtain ⟨q, a, b, c⟩ := hCE.near h₁ h₂ hs₁ hs₃ h; exact hmiss q a c b)
      (mul_ne_zero (ne hs₂) fun h => hno p h₁ h h₂)
  have hC {p} (h₁ : D.pow p = 0) (h₂ : E.pow p = 0) : s₁ * C.pow p < 0 :=
    lt_of_le_of_ne (not_lt.1 fun h => by
      obtain ⟨q, a, b, c⟩ := hDE.near h₁ h₂ hs₂ hs₃ h; exact hmiss q c a b)
      (mul_ne_zero (ne hs₁) fun h => hno p h h₁ h₂)
  obtain ⟨a, a', aC, aD, aC', aD', ha⟩ := hCD.points
  obtain ⟨b, -, bC, bE, -⟩ := hCE.points
  obtain ⟨c, -, cD, cE, -⟩ := hDE.points
  -- both crossings of `C`, `D` lie on the same side of `E`, so the determinant is negative
  have hdet : C.det D E < 0 := by
    have h₁ := mul_pos hCD.gap_pos (mul_pos_of_neg_of_neg (hE aC aD) (hE aC' aD'))
    have h₂ : C.gap D * (s₃ * E.pow a * (s₃ * E.pow a')) = -4 * C.det D E := by
      rw [← ha E]; linear_combination C.gap D * E.pow a * E.pow a' * hs₃
    linarith
  have dist_pos' {p q : Plane} (h : p ≠ q) : 0 < dist p q ^ 2 := by have := dist_pos.2 h; positivity
  -- the signs of two cofactors
  have hcof {n r x y g : ℝ} (hn : 0 < n) (h : 4 * C.det D E * n ^ 2 + 4 * n * x * y * g = r ^ 2 * x ^ 2 * y ^ 2)
      {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (hx : s * x < 0) (hy : t * y < 0) : 0 < t * s * g := by
    have h₁ := mul_pos_of_neg_of_neg hx hy
    have h₂ : 0 < 4 * n * x * y * g := by
      have := mul_pos (neg_pos.2 hdet) (pow_pos hn 2)
      linarith [sq_nonneg (r * x * y), show (r * x * y) ^ 2 = r ^ 2 * x ^ 2 * y ^ 2 by ring]
    refine pos_of_mul_pos_right (a := 4 * n * (s * x * (t * y))) ?_ (by positivity)
    calc 0 < 4 * n * x * y * g := h₂
      _ = _ := by linear_combination -4 * n * x * y * g * (hs + s ^ 2 * ht)
  have k₁ := hcof (dist_pos' (p := b) (q := a) fun h => hno a aC aD (h ▸ bE)) (cofactor aC aD bC bE) hs₃ hs₂ (hE aC aD) (hD bC bE)
  have k₂ := hcof (dist_pos' (p := c) (q := a) fun h => hno a aC aD (h ▸ cE)) (det_swap C D E ▸ cofactor aD aC cD cE) hs₃ hs₁
    (hE aC aD) (hC cD cE)
  rw [gram_comm D C] at k₂
  rw [gram_eq, gram_eq, gram_eq] at k₁ k₂
  have q {s t x : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (hx : x ^ 2 < 1) : (s * t * x) ^ 2 < 1 := by
    rw [mul_pow, mul_pow, hs, ht]; linarith
  have := sum_lt_pi (q hs₂ hs₃ hDE.cosLens_sq) (q hs₁ hs₃ hCE.cosLens_sq) (q hs₁ hs₂ hCD.cosLens_sq) ?_ ?_ ?_
  · linarith
  · refine neg_of_mul_neg_right (a := C.radius ^ 2 * D.radius ^ 2 * E.radius ^ 2) ?_ (by positivity)
    refine lt_of_eq_of_lt ?_ hdet
    rw [det, gram_eq, gram_eq, gram_eq]
    simp only [mul_pow, hs₁, hs₂, hs₃]
    linear_combination -2 * C.radius ^ 2 * D.radius ^ 2 * E.radius ^ 2 * C.cosLens D * C.cosLens E * D.cosLens E *
      (hs₁ + s₁ ^ 2 * hs₂ + s₁ ^ 2 * s₂ ^ 2 * hs₃)
  · refine pos_of_mul_pos_right (a := C.radius ^ 2 * D.radius * E.radius) ?_ (by positivity)
    refine lt_of_lt_of_eq k₁ ?_
    linear_combination -s₂ * s₃ * C.radius ^ 2 * D.radius * E.radius * C.cosLens D * C.cosLens E * hs₁
  · refine pos_of_mul_pos_right (a := D.radius ^ 2 * C.radius * E.radius) ?_ (by positivity)
    refine lt_of_lt_of_eq k₂ ?_
    linear_combination -s₁ * s₃ * D.radius ^ 2 * C.radius * E.radius * C.cosLens D * D.cosLens E * hs₂

end Circle

end CircleCount
