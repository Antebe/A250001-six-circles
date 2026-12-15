import CircleCount.ProdCert.Sound
import ProdCheck.Box

/-!
# Soundness of the box checker (toric charts)

`checkBox_sound`: if `checkBox order E bx = true`, then for no quadric `q` and no `y ∈ (0,1)³` are all terms of the box
certificate positive (non-negative for `R`, `S`) at the gaps `g = chartU E x`, `x = boxX bx y` (the point of the box at
`y`), the terms being the real-valued `termR order I4` of `CircleCount.ProdCert.Sound`.
-/

namespace ProdCert

open UPoly

section BoxEval

variable {R : Type*} [CommRing R]

/-- a point of `R³` as a point of `R⁴` with last coordinate `1` (the monomials of the chart and box coordinates have
exponent `0` in the fourth place) -/
def pt3 (x : Fin 3 → R) : Fin 4 → R := fun j => if h : j.val < 3 then x ⟨j.val, h⟩ else 1

/-- the gaps at the point `x` of the chart with exponent matrix `E` (`g_root = 1`): `g_a = Π_j x_j^(E a j)` -/
def chartU (E : Array (Array Nat)) (x : Fin 3 → R) : Fin 4 → R :=
  fun a => x 0 ^ ((E.getD a #[]).getD 0 0) * x 1 ^ ((E.getD a #[]).getD 1 0) * x 2 ^ ((E.getD a #[]).getD 2 0)

theorem eval_chartExp (E : Array (Array Nat)) (x : Fin 3 → R) (m : UMono) :
    m.eval (chartU E x) = (chartExp E m).eval (pt3 x) := by
  simp only [UMono.eval, chartU, chartExp, pt3]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : Nat) = 3 from rfl,
    show (0 : Nat) < 3 from by norm_num, show (1 : Nat) < 3 from by norm_num, show (2 : Nat) < 3 from by norm_num,
    dif_pos, lt_irrefl, dite_false, one_pow, mul_one, Fin.zero_eta, Fin.mk_one]
  simp only [pow_add, mul_pow, ← pow_mul, show ∀ h : (2 : Nat) < 3, (⟨2, h⟩ : Fin 3) = 2 from fun _ => rfl]
  ring

/-- `Σ c q_i q_j m(u)` over a flat list -/
def flatEval (q : Nat → R) (u : Fin 4 → R) (l : List (Nat × UMono × Int)) : R :=
  (l.map fun x => (x.2.2 : R) * (q (qqA x.1) * q (qqB x.1) * x.2.1.eval u)).sum

@[simp] theorem UMono.mul_one' (m : UMono) : m.mul UMono.one = m := by
  cases m; simp [UMono.mul, UMono.one]

theorem flatEval_flat (q : Nat → R) (u : Fin 4 → R) (F : Array UPoly) : flatEval q u (flat F) = qeval q u F := by
  have := sum_map_flat q u UMono.one F
  simp only [UMono.eval_one, one_mul] at this
  rw [← this, flatEval]
  simp only [UMono.mul_one']

theorem flatEval_chartFlat (q : Nat → R) (E : Array (Array Nat)) (x : Fin 3 → R) (F : Array UPoly) :
    flatEval q (pt3 x) (chartFlat E F) = qeval q (chartU E x) F := by
  rw [← flatEval_flat, flatEval, flatEval, chartFlat, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Function.comp, eval_chartExp]

theorem flatMin_le_aux (l : List (Nat × UMono × Int)) (m0 : UMono) :
    ((flatMin l m0).e0 ≤ m0.e0 ∧ (flatMin l m0).e1 ≤ m0.e1 ∧ (flatMin l m0).e2 ≤ m0.e2 ∧ (flatMin l m0).e3 ≤ m0.e3) ∧
    ∀ z ∈ l, (flatMin l m0).e0 ≤ z.2.1.e0 ∧ (flatMin l m0).e1 ≤ z.2.1.e1 ∧ (flatMin l m0).e2 ≤ z.2.1.e2 ∧
      (flatMin l m0).e3 ≤ z.2.1.e3 := by
  induction l generalizing m0 with
  | nil => simp [flatMin]
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih ⟨Nat.min m0.e0 y.2.1.e0, Nat.min m0.e1 y.2.1.e1, Nat.min m0.e2 y.2.1.e2,
      Nat.min m0.e3 y.2.1.e3⟩
    have e : flatMin (y :: l) m0 = flatMin l ⟨Nat.min m0.e0 y.2.1.e0, Nat.min m0.e1 y.2.1.e1,
      Nat.min m0.e2 y.2.1.e2, Nat.min m0.e3 y.2.1.e3⟩ := rfl
    rw [e]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact le_trans h1.1 (Nat.min_le_left _ _)
    · exact le_trans h1.2.1 (Nat.min_le_left _ _)
    · exact le_trans h1.2.2.1 (Nat.min_le_left _ _)
    · exact le_trans h1.2.2.2 (Nat.min_le_left _ _)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨le_trans h1.1 (Nat.min_le_right _ _), le_trans h1.2.1 (Nat.min_le_right _ _),
          le_trans h1.2.2.1 (Nat.min_le_right _ _), le_trans h1.2.2.2 (Nat.min_le_right _ _)⟩
      · exact h2 z hz

theorem UMono.eval_sub (u : Fin 4 → R) (m low : UMono) (h0 : low.e0 ≤ m.e0) (h1 : low.e1 ≤ m.e1)
    (h2 : low.e2 ≤ m.e2) (h3 : low.e3 ≤ m.e3) : m.eval u = low.eval u * (m.sub low).eval u := by
  simp only [UMono.eval, UMono.sub]
  rw [show m.e0 = low.e0 + (m.e0 - low.e0) by omega, show m.e1 = low.e1 + (m.e1 - low.e1) by omega,
    show m.e2 = low.e2 + (m.e2 - low.e2) by omega, show m.e3 = low.e3 + (m.e3 - low.e3) by omega]
  simp only [Nat.add_sub_cancel_left, pow_add]
  ring

/-- the divided term times the divided-out monomial is the term -/
theorem flatEval_divLow (q : Nat → R) (u : Fin 4 → R) (l : List (Nat × UMono × Int)) :
    flatEval q u l = (flatMin l (flatMax l)).eval u * flatEval q u (divLow l) := by
  unfold divLow flatEval
  rw [List.map_map, ← sum_map_mul_left']
  congr 1
  apply List.map_congr_left
  intro z hz
  obtain ⟨h0, h1, h2, h3⟩ := (flatMin_le_aux l (flatMax l)).2 z hz
  simp only [Function.comp]
  rw [UMono.eval_sub u z.2.1 _ h0 h1 h2 h3]
  ring

end BoxEval

section BoxSubst

variable {R : Type*} [Field R]

theorem listSum_range (f : Nat → R) (n : Nat) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem getD_modify' {α : Type*} (A : Array α) (k p : Nat) (f : α → α) (d : α) (hk : k < A.size) :
    (A.modify k f).getD p d = if p = k then f (A.getD k d) else A.getD p d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hpk : p = k
  · subst hpk; simp [Array.getElem?_eq_getElem hk]
  · simp [Ne.symm hpk, hpk]

/-- weighted sum of the values of a vector of polynomials -/
def vsum (W : Nat → R) (u : Fin 4 → R) (N : Nat) (A : Array UPoly) : R :=
  ∑ n ∈ Finset.range N, W n * UPoly.eval u (A.getD n [])

theorem vsum_modify (W : Nat → R) (u : Fin 4 → R) (N : Nat) (A : Array UPoly) (k : Nat) (p' : UPoly)
    (hk : k < A.size) (hN : A.size = N) :
    vsum W u N (A.modify k (fun p => p' ++ p)) = vsum W u N A + W k * UPoly.eval u p' := by
  unfold vsum
  have e : ∀ n ∈ Finset.range N, W n * UPoly.eval u ((A.modify k (fun p => p' ++ p)).getD n []) =
      W n * UPoly.eval u (A.getD n []) + (if n = k then W n * UPoly.eval u p' else 0) := by
    intro n _
    rw [getD_modify' A k n _ [] hk]
    by_cases h : n = k
    · subst h; simp; ring
    · simp [h]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
    Finset.sum_ite_eq_of_mem' (Finset.range N) k _ (Finset.mem_range.mpr (by omega))]

theorem vsum_foldl (W : Nat → R) (u : Fin 4 → R) (N : Nat) {β : Type*} (key : β → Nat) (g : β → UPoly) :
    ∀ (l : List β) (A : Array UPoly), A.size = N → (∀ x ∈ l, key x < N) →
      vsum W u N (l.foldl (fun A x => A.modify (key x) fun p => g x ++ p) A) =
        vsum W u N A + (l.map fun x => W (key x) * UPoly.eval u (g x)).sum
  | [], A, _, _ => by simp
  | x :: l, A, hA, hl => by
    rw [List.foldl_cons, vsum_foldl W u N key g l _ (by rw [Array.size_modify]; exact hA)
      (fun y hy => hl y (List.mem_cons_of_mem _ hy)),
      vsum_modify W u N A _ _ (by rw [hA]; exact hl x (List.mem_cons_self ..)) hA]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem vsum_replicate (W : Nat → R) (u : Fin 4 → R) (N M : Nat) : vsum W u N (Array.replicate M []) = 0 := by
  unfold vsum
  apply Finset.sum_eq_zero
  intro n _
  by_cases h : n < M <;> simp [Array.getD, h]

theorem vsum_map_norm (W : Nat → R) (u : Fin 4 → R) (N : Nat) (A : Array UPoly) :
    vsum W u N (A.map norm) = vsum W u N A := by
  unfold vsum
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : n < A.size
  · rw [getD_map _ _ _ _ [] h, eval_norm]
  · simp [Array.getD, h]

theorem eval_affP (y : Fin 3 → R) (j : Nat) (hj : j < 3) (a b : Int) :
    UPoly.eval (pt3 y) (affP j a b) = (a : R) + (b : R) * y ⟨j, hj⟩ := by
  rw [affP, eval_norm]
  interval_cases j <;> simp [UMono.var, UMono.eval, UMono.one, pt3]

theorem eval_powP (u : Fin 4 → R) (p : UPoly) (e : Nat) : UPoly.eval u (powP p e) = (UPoly.eval u p) ^ e := by
  induction e with
  | zero => simp [powP]
  | succ e ih => simp [powP, ih, pow_succ]

theorem eval_affPow (y : Fin 3 → R) (j : Nat) (hj : j < 3) (a b d : Int) (deg e : Nat) (he : e ≤ deg)
    (hd : (d : R) ≠ 0) :
    UPoly.eval (pt3 y) (affPow j a b d deg e) = (d : R) ^ deg * (((a : R) + (b : R) * y ⟨j, hj⟩) / d) ^ e := by
  rw [affPow, eval_smul, eval_powP, eval_affP y j hj, div_pow]
  push_cast
  have hpow : (d : R) ^ deg = (d : R) ^ (deg - e) * (d : R) ^ e := by rw [← pow_add, Nat.sub_add_cancel he]
  rw [hpow]
  field_simp

/-- the point of the box at `y`: `x_j = (a_j + b_j y_j) / d_j` -/
def boxX (bx : Box) (y : Fin 3 → R) : Fin 3 → R :=
  fun j => ((bx.a.getD j 0 : R) + (bx.b.getD j 0 : R) * y j) / (bx.d.getD j 1 : R)

/-- the constant `Π_j d_j^(deg_j)` -/
def boxK (bx : Box) (deg : UMono) : R :=
  (bx.d.getD 0 1 : R) ^ deg.e0 * (bx.d.getD 1 1 : R) ^ deg.e1 * (bx.d.getD 2 1 : R) ^ deg.e2

/-- the term polynomial in `y` evaluates to `Π_j d_j^(deg_j)` times the divided term at the point of the box -/
theorem qeval_boxG (bx : Box) (deg : UMono) (l : List (Nat × UMono × Int)) (q : Nat → R) (y : Fin 3 → R)
    (hd : ∀ j, j < 3 → (bx.d.getD j 1 : R) ≠ 0)
    (hl : ∀ z ∈ l, z.1 < 55 ∧ z.2.1.e0 ≤ deg.e0 ∧ z.2.1.e1 ≤ deg.e1 ∧ z.2.1.e2 ≤ deg.e2) :
    qeval q (pt3 y) (boxG bx deg l) = boxK bx deg * flatEval q (pt3 (boxX bx y)) l := by
  unfold boxG
  simp only
  have hq : ∀ F : Array UPoly, qeval q (pt3 y) F = vsum (fun n => q (qqA n) * q (qqB n)) (pt3 y) 55 F := by
    intro F; unfold qeval vsum evalV; rw [listSum_range]
  rw [hq, vsum_map_norm, vsum_foldl _ _ _ (fun x => x.1) _ l _ (by simp) (fun z hz => (hl z hz).1),
    vsum_replicate, zero_add, flatEval, ← sum_map_mul_left']
  congr 1
  apply List.map_congr_left
  intro z hz
  obtain ⟨_, h0, h1, h2⟩ := hl z hz
  rw [eval_smul, mul3_eval, getD_ofFn _ _ _ (by omega), getD_ofFn _ _ _ (by omega), getD_ofFn _ _ _ (by omega),
    eval_affPow y 0 (by norm_num) _ _ _ _ _ h0 (hd 0 (by norm_num)),
    eval_affPow y 1 (by norm_num) _ _ _ _ _ h1 (hd 1 (by norm_num)),
    eval_affPow y 2 (by norm_num) _ _ _ _ _ h2 (hd 2 (by norm_num))]
  simp only [boxK, boxX, UMono.eval, pt3]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : Nat) = 3 from rfl,
    show (0 : Nat) < 3 from by norm_num, show (1 : Nat) < 3 from by norm_num, show (2 : Nat) < 3 from by norm_num,
    dite_true, lt_irrefl, dite_false, one_pow, mul_one, Fin.zero_eta, Fin.mk_one,
    show ∀ h : (2 : Nat) < 3, (⟨2, h⟩ : Fin 3) = 2 from fun _ => rfl]
  ring

theorem eval_bernP (y : Fin 3 → R) (beta k : UMono) :
    UPoly.eval (pt3 y) (bernP beta k) = beta.eval (pt3 y) *
      ((1 - y 0) ^ (k.e0 - beta.e0) * (1 - y 1) ^ (k.e1 - beta.e1) * (1 - y 2) ^ (k.e2 - beta.e2)) := by
  rw [bernP, eval_mul, mul3_eval, eval_powP, eval_powP, eval_powP, eval_affP y 0 (by norm_num),
    eval_affP y 1 (by norm_num), eval_affP y 2 (by norm_num)]
  have h0 : ∀ h : (0 : Nat) < 3, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
  have h1 : ∀ h : (1 : Nat) < 3, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
  have h2 : ∀ h : (2 : Nat) < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
  simp only [eval_cons, eval_nil, h0, h1, h2]
  push_cast
  ring

end BoxSubst

end ProdCert
