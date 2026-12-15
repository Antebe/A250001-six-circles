import CircleCount.ProdCert.Sound
import ProdCheck.Box
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Monoid


/-!
# Soundness of the box checker (cases by toric charts)

* `checkBox_sound`: if `checkBox order E bx = true`, then for no quadric `q` and no `y ∈ (0,1)³` are
  all terms of the box certificate positive (`≥ 0` for `R`, `S`) at the gaps `g = chartU E x` of the
  point `x = boxX bx y` of the box (terms `termR order I4` of `CircleCount.ProdCert.Sound`);
* `coversCube_sound`, `chartsCover_sound`, `chartU_chartX`: the closed boxes of a chart cover the
  unit cube, some chart has every gap below its parent, the chart coordinates give back the gaps;
* `checkBCase_open`: an open set of gap vectors, closed under positive scaling, at which all terms
  of all boxes of a case are positive is empty;
* `checkBStr_sound`: the corollary for the string of a data module.
-/

set_option linter.style.longLine false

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
    dite_true, lt_irrefl, dite_false, one_pow, mul_one, Fin.zero_eta, Fin.mk_one]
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

section BoxSound

theorem vsum_boxP (W : Nat → ℝ) (u : Fin 4 → ℝ) (bx : Box) (L : Int)
    (hti : ∀ e ∈ bx.entries.toList, e.ti < bx.terms.size) :
    vsum W u bx.terms.size (boxP bx L) =
      (bx.entries.toList.map fun e => W e.ti * ((bweight L e : ℝ) * UPoly.eval u (bernP e.beta e.k))).sum := by
  unfold boxP
  rw [vsum_map_norm, ← Array.foldl_toList,
    vsum_foldl W u _ (fun e => e.ti) (fun e => smul (bweight L e) (bernP e.beta e.k)) _ _ (by simp) hti,
    vsum_replicate, zero_add]
  congr 1
  apply List.map_congr_left
  intro e _
  rw [eval_smul]

theorem size_boxP (bx : Box) (L : Int) : (boxP bx L).size = bx.terms.size := by
  unfold boxP
  rw [Array.size_map, ← Array.foldl_toList]
  generalize bx.entries.toList = es
  suffices ∀ (A : Array UPoly), (es.foldl (fun Ps e => Ps.modify e.ti fun p =>
      smul (bweight L e) (bernP e.beta e.k) ++ p) A).size = A.size by
    rw [this]; simp
  induction es with
  | nil => intro A; rfl
  | cons e es ih => intro A; rw [List.foldl_cons, ih, Array.size_modify]

theorem size_inner (r : Nat) (G : List (Nat × UMono × Int)) (P : List (UMono × Int)) (A : Array Int) :
    (P.foldl (fun A m => accum r m.2 m.1 A G) A).size = A.size := by
  induction P generalizing A with
  | nil => rfl
  | cons m P ih => rw [List.foldl_cons, ih, size_accum]

theorem denseSum_inner {R : Type*} [CommRing R] (q : Nat → R) (u : Fin 4 → R) (r : Nat)
    (G : List (Nat × UMono × Int)) :
    ∀ (P : List (UMono × Int)) (A : Array Int), (∀ m ∈ P, ∀ x ∈ G, idx r x.1 (x.2.1.mul m.1) < A.size) →
      denseSum q u r (P.foldl (fun A m => accum r m.2 m.1 A G) A) = denseSum q u r A +
        (P.map fun m => (m.2 : R) * (G.map fun x => (x.2.2 : R) * idxMono q u r (idx r x.1 (x.2.1.mul m.1))).sum).sum
  | [], A, _ => by simp
  | m :: P, A, h => by
    rw [List.foldl_cons, denseSum_inner q u r G P _ (fun m' hm' x hx => by
        rw [size_accum]; exact h m' (List.mem_cons_of_mem _ hm') x hx),
      denseSum_accum q u r _ _ G A (fun x hx => h m (List.mem_cons_self ..) x hx)]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem denseSum_outer {R : Type*} [CommRing R] (q : Nat → R) (u : Fin 4 → R) (r : Nat) (Ps : Array UPoly)
    (G : Array (List (Nat × UMono × Int))) :
    ∀ (ts : List Nat) (A : Array Int),
      (∀ t ∈ ts, ∀ m ∈ Ps.getD t [], ∀ x ∈ G.getD t [], idx r x.1 (x.2.1.mul m.1) < A.size) →
      denseSum q u r (ts.foldl (fun A t => (Ps.getD t []).foldl (fun A m => accum r m.2 m.1 A (G.getD t [])) A) A) =
        denseSum q u r A + (ts.map fun t => ((Ps.getD t []).map fun m => (m.2 : R) *
          ((G.getD t []).map fun x => (x.2.2 : R) * idxMono q u r (idx r x.1 (x.2.1.mul m.1))).sum).sum).sum
  | [], A, _ => by simp
  | t :: ts, A, h => by
    rw [List.foldl_cons, denseSum_outer q u r Ps G ts _ (fun t' ht' m hm x hx => by
        rw [size_inner]; exact h t' (List.mem_cons_of_mem _ ht') m hm x hx),
      denseSum_inner q u r _ _ A (fun m hm x hx => h t (List.mem_cons_self ..) m hm x hx)]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem le_boxDeg_aux (FX : List (List (Nat × UMono × Int))) (m0 : UMono) :
    (m0.e0 ≤ (FX.foldl (fun m l => m.max (flatMax l)) m0).e0 ∧ m0.e1 ≤ (FX.foldl (fun m l => m.max (flatMax l)) m0).e1 ∧
      m0.e2 ≤ (FX.foldl (fun m l => m.max (flatMax l)) m0).e2) ∧
    ∀ l ∈ FX, (flatMax l).e0 ≤ (FX.foldl (fun m l => m.max (flatMax l)) m0).e0 ∧
      (flatMax l).e1 ≤ (FX.foldl (fun m l => m.max (flatMax l)) m0).e1 ∧
      (flatMax l).e2 ≤ (FX.foldl (fun m l => m.max (flatMax l)) m0).e2 := by
  induction FX generalizing m0 with
  | nil => simp
  | cons l FX ih =>
    obtain ⟨h1, h2⟩ := ih (m0.max (flatMax l))
    simp only [List.foldl_cons, UMono.max] at h1 h2 ⊢
    refine ⟨⟨le_trans (Nat.le_max_left _ _) h1.1, le_trans (Nat.le_max_left _ _) h1.2.1,
      le_trans (Nat.le_max_left _ _) h1.2.2⟩, fun l' hl' => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact ⟨le_trans (Nat.le_max_right _ _) h1.1, le_trans (Nat.le_max_right _ _) h1.2.1,
        le_trans (Nat.le_max_right _ _) h1.2.2⟩
    · exact h2 l' hl'

theorem le_boxDeg (FX : Array (List (Nat × UMono × Int))) (l : List (Nat × UMono × Int)) (hl : l ∈ FX.toList)
    (z : Nat × UMono × Int) (hz : z ∈ l) :
    z.2.1.e0 ≤ (boxDeg FX).e0 ∧ z.2.1.e1 ≤ (boxDeg FX).e1 ∧ z.2.1.e2 ≤ (boxDeg FX).e2 := by
  obtain ⟨h0, h1, h2, _⟩ := le_flatMax l z hz
  obtain ⟨d0, d1, d2⟩ := (le_boxDeg_aux FX.toList UMono.one).2 l hl
  unfold boxDeg
  rw [← Array.foldl_toList]
  exact ⟨le_trans h0 d0, le_trans h1 d1, le_trans h2 d2⟩

theorem fst_lt_of_mem_divLow_chartFlat (E : Array (Array Nat)) (F : Array UPoly) (z : Nat × UMono × Int)
    (hz : z ∈ divLow (chartFlat E F)) : z.1 < 55 := by
  unfold divLow chartFlat at hz
  simp only [List.mem_map] at hz
  obtain ⟨w, ⟨v, hv, rfl⟩, rfl⟩ := hz
  exact fst_lt_of_mem_flat F v hv

theorem arr_getD_mem {α : Type*} (A : Array α) (i : Nat) (d : α) (h : i < A.size) : A.getD i d ∈ A.toList := by
  simp [Array.getD, h]

theorem arr_all_getD (A : Array Int) (p : Int → Bool) (h : A.all p = true) (i : Nat) (hi : i < A.size) :
    p (A.getD i 0) = true := by
  rw [Array.all_eq_true'] at h
  exact h _ (Array.mem_def.mpr (arr_getD_mem A i 0 hi))

/-- **Soundness of the box check.**  If `checkBox order E bx = true`, there is no quadric `q` and no `y ∈ (0,1)³` such
that every term of the certificate of the box is positive (non-negative for `R`, `S`) at the gaps `g = chartU E x` of the
point `x = boxX bx y` of the box. -/
theorem checkBox_sound (order : List Nat) (E : Array (Array Nat)) (bx : Box) (h : checkBox order E bx = true)
    (q : Nat → ℝ) (y : Fin 3 → ℝ) (hy : ∀ j, 0 < y j ∧ y j < 1) :
    ¬ ∀ e ∈ bx.entries, TermPos (bx.term e) (termR order I4 (chartU E (boxX bx y)) q (bx.term e)) := by
  intro hall
  unfold checkBox at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha3, hb3⟩, hd3⟩, ha⟩, hb⟩, hd⟩, hok⟩, hstrict⟩, hbounds⟩, hzero⟩ := h
  rw [Array.all_eq_true'] at hok
  rw [Array.any_eq_true'] at hstrict
  -- the point of the box is positive, the denominators are positive
  have hx : ∀ j : Fin 3, 0 < boxX bx y j := by
    intro j
    have h1 : (0 : ℝ) ≤ bx.a.getD j 0 := by exact_mod_cast (by simpa using arr_all_getD _ _ ha j (by omega))
    have h2 : (0 : ℝ) < bx.b.getD j 0 := by exact_mod_cast (by simpa using arr_all_getD _ _ hb j (by omega))
    have h3 : (0 : ℝ) < bx.d.getD j 1 := by
      have := arr_all_getD _ _ hd j (by omega)
      have e : bx.d.getD j 1 = bx.d.getD j 0 := by simp [Array.getD, show (j : Nat) < bx.d.size by omega]
      rw [e]; exact_mod_cast (by simpa using this)
    unfold boxX
    have := (hy j).1
    positivity
  have hdpos : ∀ j, j < 3 → (0 : ℝ) < (bx.d.getD j 1 : ℝ) := by
    intro j hj
    have := arr_all_getD _ _ hd j (by omega)
    have e : bx.d.getD j 1 = bx.d.getD j 0 := by simp [Array.getD, show j < bx.d.size by omega]
    rw [e]; exact_mod_cast (by simpa using this)
  set x := boxX bx y with hxdef
  generalize hFX : boxFX order E bx = FX at hbounds hzero
  generalize hdeg : boxDeg FX = deg at hbounds hzero
  generalize hG : boxGs bx deg FX = G at hbounds hzero
  generalize hL : ((bx.lcmDen : Nat) : Int) = L at hok hbounds hzero
  generalize hr : boxRadix bx deg = r at hbounds hzero
  have hFXsize : FX.size = bx.terms.size := by rw [← hFX]; simp [boxFX]
  have hGsize : G.size = bx.terms.size := by rw [← hG]; simp [boxGs, hFXsize]
  have hPsize := size_boxP bx L
  -- the term `t` in `y`:  V t = K · (term t) / x^low
  set V : Nat → ℝ := fun t => qeval q (pt3 y) (boxG bx deg (FX.getD t [])) with hV
  have hFXt : ∀ t, t < bx.terms.size → FX.getD t [] = divLow (chartFlat E (termP (xCache order I4)
      (bx.terms.getD t default))) := by
    intro t ht; rw [← hFX, boxFX, getD_map _ _ _ _ default ht]
  have hVt : ∀ t, t < bx.terms.size → V t = boxK bx deg * flatEval q (pt3 x) (FX.getD t []) := by
    intro t ht
    apply qeval_boxG bx deg _ q y (fun j hj => (hdpos j hj).ne')
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [hFXt t ht] at hz; exact fst_lt_of_mem_divLow_chartFlat _ _ z hz
    · rw [← hdeg]; exact le_boxDeg FX _ (arr_getD_mem FX t [] (by omega)) z hz
  have hterm : ∀ t, t < bx.terms.size → (flatMin (chartFlat E (termP (xCache order I4) (bx.terms.getD t default)))
      (flatMax (chartFlat E (termP (xCache order I4) (bx.terms.getD t default))))).eval (pt3 x) *
      flatEval q (pt3 x) (FX.getD t []) = termR order I4 (chartU E x) q (bx.terms.getD t default) := by
    intro t ht
    rw [hFXt t ht, ← flatEval_divLow, flatEval_chartFlat, qeval_termP]
  -- the dense array is the sum of the certificate
  have hGt : ∀ t, t < bx.terms.size → G.getD t [] = flat (boxG bx deg (FX.getD t [])) := by
    intro t ht; rw [← hG, boxGs, getD_map _ _ _ _ [] (by omega)]
  rw [boxBounds, List.all_eq_true] at hbounds
  have hb : ∀ t ∈ List.range (boxP bx L).size, ∀ m ∈ (boxP bx L).getD t [], ∀ z ∈ G.getD t [],
      z.1 < 55 ∧ (z.2.1.mul m.1).lt r = true := by
    intro t ht m hm z hz
    have ht' : t < bx.terms.size := by rw [← hPsize]; exact List.mem_range.mp ht
    have h1 := hbounds t ht
    rw [List.all_eq_true] at h1
    refine ⟨?_, lt_of_le_flatMax _ z hz m.1 r (h1 m hm)⟩
    rw [hGt t ht'] at hz; exact fst_lt_of_mem_flat _ z hz
  have hsum := denseSum_outer q (pt3 y) r (boxP bx L) G (List.range (boxP bx L).size) (Array.replicate (55 * r ^ 4) 0)
    (fun t ht m hm z hz => by
      obtain ⟨h1, h2⟩ := hb t ht m hm z hz
      rw [Array.size_replicate]; exact idx_lt r z.1 _ h1 h2)
  rw [denseSum_replicate_zero, zero_add] at hsum
  have hz0 := denseSum_eq_zero q (pt3 y) r _ hzero
  unfold boxArray at hz0
  rw [hz0] at hsum
  -- regroup:  Σ_t P_t(y) V t
  have hinner : ∀ t ∈ List.range (boxP bx L).size,
      (((boxP bx L).getD t []).map (fun m => (m.2 : ℝ) * ((G.getD t []).map fun z => (z.2.2 : ℝ) *
        idxMono q (pt3 y) r (idx r z.1 (z.2.1.mul m.1))).sum)).sum =
      V t * UPoly.eval (pt3 y) ((boxP bx L).getD t []) := by
    intro t ht
    have ht' : t < bx.terms.size := by rw [← hPsize]; exact List.mem_range.mp ht
    rw [UPoly.eval, ← sum_map_mul_left']
    congr 1
    apply List.map_congr_left
    intro m hm
    have e1 : ((G.getD t []).map fun z => (z.2.2 : ℝ) * idxMono q (pt3 y) r (idx r z.1 (z.2.1.mul m.1))) =
        ((G.getD t []).map fun z => (z.2.2 : ℝ) * (q (qqA z.1) * q (qqB z.1) * (z.2.1.mul m.1).eval (pt3 y))) := by
      apply List.map_congr_left
      intro z hz
      obtain ⟨h1, h2⟩ := hb t ht m hm z hz
      simp only [UMono.lt, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨⟨l0, l1⟩, l2⟩, _⟩ := h2
      rw [idxMono_idx q (pt3 y) r z.1 _ h1 l0 l1 l2]
    rw [e1, hGt t ht', sum_map_flat]
    ring
  rw [List.map_congr_left hinner] at hsum
  have hvs : ((List.range (boxP bx L).size).map fun t => V t * UPoly.eval (pt3 y) ((boxP bx L).getD t [])).sum =
      vsum V (pt3 y) bx.terms.size (boxP bx L) := by
    rw [listSum_range, hPsize]; rfl
  have hti : ∀ e ∈ bx.entries.toList, e.ti < bx.terms.size := by
    intro e he
    have := hok e (Array.mem_def.mpr he)
    simp only [bentryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1
  rw [hvs, vsum_boxP V (pt3 y) bx L hti] at hsum
  -- every summand is non-negative, one is positive
  have hK : (0 : ℝ) < boxK bx deg := by
    unfold boxK
    have := hdpos 0 (by norm_num); have := hdpos 1 (by norm_num); have := hdpos 2 (by norm_num)
    positivity
  have hpt : ∀ j, 0 < pt3 x j := by
    intro j; unfold pt3; split_ifs
    · exact hx _
    · exact one_pos
  have hpty : ∀ j, 0 < pt3 y j := by
    intro j; unfold pt3; split_ifs
    · exact (hy _).1
    · exact one_pos
  have hsign : ∀ e ∈ bx.entries.toList, (TermPos (bx.term e) (V e.ti)) := by
    intro e he
    have hte := hti e he
    have h1 := hterm e.ti hte
    have h2 := hVt e.ti hte
    have h3 := hall e (Array.mem_def.mpr he)
    unfold Box.term at h3 ⊢
    generalize bx.terms.getD e.ti default = T at h1 h3 ⊢
    have hlow := UMono.eval_pos (pt3 x) hpt (flatMin (chartFlat E (termP (xCache order I4) T))
      (flatMax (chartFlat E (termP (xCache order I4) T))))
    generalize UMono.eval (pt3 x) (flatMin (chartFlat E (termP (xCache order I4) T))
      (flatMax (chartFlat E (termP (xCache order I4) T)))) = lw at h1 hlow
    generalize flatEval q (pt3 x) (FX.getD e.ti []) = fe at h1 h2
    rw [← h1] at h3
    rw [h2]
    unfold TermPos at h3 ⊢
    split_ifs at h3 ⊢
    · exact mul_pos hK (pos_of_mul_pos_right h3 hlow.le)
    · exact mul_nonneg hK.le (nonneg_of_mul_nonneg_right h3 hlow)
  have hbern : ∀ e : BEntry, 0 < UPoly.eval (pt3 y) (bernP e.beta e.k) := by
    intro e
    rw [eval_bernP]
    have := UMono.eval_pos (pt3 y) hpty e.beta
    have h0 : 0 < 1 - y 0 := by linarith [(hy 0).2]
    have h1 : 0 < 1 - y 1 := by linarith [(hy 1).2]
    have h2 : 0 < 1 - y 2 := by linarith [(hy 2).2]
    positivity
  have hw : ∀ e ∈ bx.entries.toList, (0 : ℝ) < bweight L e := by
    intro e he
    have := hok e (Array.mem_def.mpr he)
    simp only [bentryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1.2
  have hpos : 0 < (bx.entries.toList.map fun e => V e.ti * ((bweight L e : ℝ) *
      UPoly.eval (pt3 y) (bernP e.beta e.k))).sum := by
    apply sum_pos_of_exists
    · intro e he
      have h1 := hsign e he
      unfold TermPos at h1
      split_ifs at h1
      · exact (mul_pos h1 (mul_pos (hw e he) (hbern e))).le
      · exact mul_nonneg h1 (mul_pos (hw e he) (hbern e)).le
    · obtain ⟨e, he, hs⟩ := hstrict
      refine ⟨e, Array.mem_def.mp he, ?_⟩
      have h1 := hsign e (Array.mem_def.mp he)
      unfold TermPos at h1
      simp only [hs, ↓reduceIte] at h1
      exact mul_pos h1 (mul_pos (hw e (Array.mem_def.mp he)) (hbern e))
  linarith

end BoxSound


/-! ### The closed boxes of a chart cover the unit cube -/

section Cube

/-- the value of a fraction (numerator, denominator) -/
noncomputable def valQ (p : Int × Int) : ℝ := (p.1 : ℝ) / (p.2 : ℝ)

/-- the point of the box at `y` is `lo + (hi - lo) y`: the open box is `{lo < x < hi}` -/
theorem boxX_eq (bx : Box) (y : Fin 3 → ℝ) (j : Fin 3) (hd : (bx.d.getD j 1 : ℝ) ≠ 0) :
    boxX bx y j = valQ (bx.loQ j) + (valQ (bx.hiQ j) - valQ (bx.loQ j)) * y j := by
  unfold boxX valQ Box.loQ Box.hiQ
  push_cast
  field_simp
  ring

theorem valQ_le (p p' : Int × Int) (hp : 0 < p.2) (hp' : 0 < p'.2) (h : qle p p' = true) : valQ p ≤ valQ p' := by
  unfold qle at h
  simp only [decide_eq_true_eq] at h
  unfold valQ
  rw [div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast hp')]
  exact_mod_cast h

theorem mem_cellsQ : ∀ (l : List (Int × Int)) (c : (Int × Int) × (Int × Int)), c ∈ cellsQ l → c.1 ∈ l ∧ c.2 ∈ l
  | a :: b :: rest, c, h => by
    simp only [cellsQ, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_cellsQ (b :: rest) c (by simpa [cellsQ] using h)
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  | [a], c, h => by simp [cellsQ] at h
  | [], c, h => by simp [cellsQ] at h

theorem cells_ivt (x : ℝ) : ∀ (a : Int × Int) (rest : List (Int × Int)) (hr : rest ≠ []),
    valQ a ≤ x → x ≤ valQ (rest.getLast hr) → ∃ c ∈ cellsQ (a :: rest), valQ c.1 ≤ x ∧ x ≤ valQ c.2
  | _, [], hr, _, _ => absurd rfl hr
  | a, b :: rest, _, ha, hl => by
    by_cases hb : x ≤ valQ b
    · exact ⟨(a, b), by simp [cellsQ], ha, hb⟩
    · replace hb := lt_of_not_ge hb
      cases rest with
      | nil => simp only [List.getLast_singleton] at hl; linarith
      | cons c rest' =>
        obtain ⟨cl, hcl, h1, h2⟩ := cells_ivt x b (c :: rest') (by simp) hb.le (by
          rwa [List.getLast_cons (by simp)] at hl)
        exact ⟨cl, by simp only [cellsQ]; exact List.mem_cons_of_mem _ hcl, h1, h2⟩

/-- a point of `[0,1]` lies in a cell of a grid that passes `gridOk` -/
theorem gridOk_cell (g : List (Int × Int)) (h : gridOk g = true) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ c ∈ cellsQ g, valQ c.1 ≤ x ∧ x ≤ valQ c.2 ∧ 0 < c.1.2 ∧ 0 < c.2.2 := by
  match g, h with
  | a :: b :: rest, h =>
    simp only [gridOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpos, h0⟩, h1⟩ := h
    have v0 : valQ (0, 1) = 0 := by simp [valQ]
    have v1 : valQ (1, 1) = 1 := by simp [valQ]
    have ha : valQ a ≤ x := by
      have := valQ_le a (0, 1) (hpos a (by simp)) (by norm_num) h0
      linarith [hx.1]
    have hl : x ≤ valQ ((b :: rest).getLast (by simp)) := by
      have hlast := hpos _ (List.mem_cons_of_mem _ (List.getLast_mem (by simp)))
      have := valQ_le (1, 1) _ (by norm_num) hlast h1
      linarith [hx.2]
    obtain ⟨c, hc, hc1, hc2⟩ := cells_ivt x a (b :: rest) (by simp) ha hl
    obtain ⟨m1, m2⟩ := mem_cellsQ _ c hc
    exact ⟨c, hc, hc1, hc2, hpos _ m1, hpos _ m2⟩

/-- **The closed boxes of a chart cover the unit cube.** -/
theorem coversCube_sound (boxes : Array Box) (h : coversCube boxes = true) (x : Fin 3 → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ bx ∈ boxes, ∀ j : Fin 3, valQ (bx.loQ j) ≤ x j ∧ x j ≤ valQ (bx.hiQ j) := by
  unfold coversCube at h
  simp only [Bool.and_eq_true, List.all_eq_true, Array.all_eq_true', Array.any_eq_true'] at h
  obtain ⟨⟨⟨⟨g0, g1⟩, g2⟩, hd⟩, hc⟩ := h
  obtain ⟨c0, hc0, l0, u0, p0, q0⟩ := gridOk_cell _ g0 (x 0) (hx 0)
  obtain ⟨c1, hc1, l1, u1, p1, q1⟩ := gridOk_cell _ g1 (x 1) (hx 1)
  obtain ⟨c2, hc2, l2, u2, p2, q2⟩ := gridOk_cell _ g2 (x 2) (hx 2)
  obtain ⟨bx, hbx, hin⟩ := hc c0 hc0 c1 hc1 c2 hc2
  obtain ⟨⟨⟨⟨⟨i0, j0⟩, i1⟩, j1⟩, i2⟩, j2⟩ := hin
  have hdb := hd bx hbx
  simp only [decide_eq_true_eq] at hdb
  obtain ⟨hd3, hdp⟩ := hdb
  have hdj : ∀ j, j < 3 → 0 < bx.d.getD j 1 := by
    intro j hj
    have hm : bx.d.getD j 1 ∈ bx.d := by
      simp only [Array.getD, show j < bx.d.size by omega, dite_true]; exact Array.getElem_mem _
    simpa using hdp _ hm
  refine ⟨bx, hbx, fun j => ?_⟩
  fin_cases j
  · exact ⟨le_trans (valQ_le _ _ (hdj 0 (by norm_num)) p0 i0) l0,
      le_trans u0 (valQ_le _ _ q0 (hdj 0 (by norm_num)) j0)⟩
  · exact ⟨le_trans (valQ_le _ _ (hdj 1 (by norm_num)) p1 i1) l1,
      le_trans u1 (valQ_le _ _ q1 (hdj 1 (by norm_num)) j1)⟩
  · exact ⟨le_trans (valQ_le _ _ (hdj 2 (by norm_num)) p2 i2) l2,
      le_trans u2 (valQ_le _ _ q2 (hdj 2 (by norm_num)) j2)⟩

end Cube


/-! ### Charts: every gap vector lies in a chart, the chart coordinates give back the gaps -/

section Charts

theorem perms4_complete : ∀ l ∈ List.permutations' [0, 1, 2, 3], l ∈ perms4 := by decide

theorem mem_perms4 (l : List Nat) (h : l.Perm [0, 1, 2, 3]) : l ∈ perms4 :=
  perms4_complete l (List.mem_permutations'.mpr h)

theorem posOf_spec : ∀ (l : List Nat) (a : Nat), a ∈ l → ∃ h : posOf l a < l.length, l[posOf l a] = a
  | [], a, ha => absurd ha (by simp)
  | x :: xs, a, ha => by
    by_cases hx : x = a
    · subst hx; exact ⟨by simp [posOf], by simp [posOf]⟩
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hx
        · exact h
      obtain ⟨h1, h2⟩ := posOf_spec xs a ha'
      have e : posOf (x :: xs) a = posOf xs a + 1 := by simp [posOf, hx]
      exact ⟨by rw [e]; simp; omega, by simp only [e, List.getElem_cons_succ]; exact h2⟩

/-- some order of `perms4` lists the gaps `g` increasingly -/
theorem exists_sorted_perm (g : Nat → ℝ) :
    ∃ perm ∈ perms4, ∀ a b, a ∈ perm → b ∈ perm → posOf perm a < posOf perm b → g a ≤ g b := by
  classical
  let le : Nat → Nat → Bool := fun a b => decide (g a ≤ g b)
  refine ⟨[0, 1, 2, 3].mergeSort le, mem_perms4 _ (List.mergeSort_perm _ _), ?_⟩
  intro a b ha hb hab
  have hs := List.pairwise_mergeSort (le := le)
    (fun a b c h1 h2 => by simp only [le, decide_eq_true_eq] at *; linarith)
    (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) [0, 1, 2, 3]
  obtain ⟨hia, hia'⟩ := posOf_spec _ a ha
  obtain ⟨hib, hib'⟩ := posOf_spec _ b hb
  have := List.pairwise_iff_getElem.mp hs _ _ hia hib hab
  rw [hia', hib'] at this
  simpa [le] using this

/-- the charts cover: for gaps `g`, some chart has every non-root gap below its parent -/
theorem chartsCover_sound (pars : List (Array Int)) (h : chartsCover pars = true) (g : Nat → ℝ) :
    ∃ par ∈ pars, ∀ a, a < 4 → par.getD a 0 ≠ -1 → (par.getD a 0).toNat < 4 → g a ≤ g (par.getD a 0).toNat := by
  obtain ⟨perm, hperm, hsort⟩ := exists_sorted_perm g
  unfold chartsCover at h
  rw [List.all_eq_true] at h
  obtain ⟨par, hpar, hall⟩ := List.any_eq_true.mp (h perm hperm)
  rw [List.all_eq_true] at hall
  have hmem : ∀ b, b < 4 → b ∈ perm := by
    intro b hb
    have hp : perm.Perm [0, 1, 2, 3] := by
      simp only [perms4, List.mem_cons, List.not_mem_nil, or_false] at hperm
      rcases hperm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; decide)
    exact hp.mem_iff.mpr (by interval_cases b <;> simp)
  refine ⟨par, hpar, fun a ha hne hlt => ?_⟩
  have := hall a (List.mem_range.mpr ha)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact absurd h1 hne
  · exact hsort a _ (hmem a ha) (hmem _ hlt) h1

theorem UMono.eval_pow' {R : Type*} [CommRing R] (u : Fin 4 → R) (m : UMono) (k : Nat) :
    (m.pow k).eval u = (m.eval u) ^ k := by
  simp only [UMono.eval, UMono.pow, ← pow_mul, mul_pow]
  ring_nf

theorem UMono.eval_var_fin {R : Type*} [CommRing R] (u : Fin 4 → R) (a : Fin 4) : (UMono.var a.val).eval u = u a := by
  fin_cases a <;> simp [UMono.var, UMono.eval]

/-- the chart coordinates of the gaps `g`: `x_j = g_(n_j) / g_(par n_j)` -/
noncomputable def chartX (par : Array Int) (g : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun j => (UMono.var ((chartNodes par).getD j 0)).eval g / (UMono.var (chartParent par j)).eval g

theorem UMono.eval_pos' (g : Fin 4 → ℝ) (hg : ∀ t, 0 < g t) (m : UMono) : 0 < m.eval g := UMono.eval_pos g hg m

/-- at the chart coordinates of `g`, the gaps of the chart point are `g / g_root` -/
theorem chartU_chartX (par : Array Int) (E : Array (Array Nat)) (h : telescopeOk par E = true) (g : Fin 4 → ℝ)
    (hg : ∀ t, 0 < g t) (a : Fin 4) :
    chartU E (chartX par g) a = g a / (UMono.var (chartRoot par)).eval g := by
  unfold telescopeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have ha := h.2 a.val (List.mem_range.mpr a.isLt)
  have he := congrArg (fun m => UMono.eval g m) ha
  simp only [UMono.eval_mul, UMono.eval_pow', UMono.eval_var_fin] at he
  have p1 := UMono.eval_pos' g hg (UMono.var ((chartNodes par).getD 0 0))
  have p2 := UMono.eval_pos' g hg (UMono.var ((chartNodes par).getD 1 0))
  have p3 := UMono.eval_pos' g hg (UMono.var ((chartNodes par).getD 2 0))
  have q1 := UMono.eval_pos' g hg (UMono.var (chartParent par 0))
  have q2 := UMono.eval_pos' g hg (UMono.var (chartParent par 1))
  have q3 := UMono.eval_pos' g hg (UMono.var (chartParent par 2))
  have r0 := UMono.eval_pos' g hg (UMono.var (chartRoot par))
  unfold chartU chartX
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, div_pow]
  rw [eq_div_iff r0.ne']
  field_simp
  linear_combination he

end Charts

/-! ### What a checked box certificate proves -/

section BCertificate

/-- the box `bx` of the chart with exponent matrix `E` (chamber `order`) holds no point at which all terms of its
certificate are positive (non-negative for `R`, `S`): for no quadric `q` and no `y ∈ (0,1)³`, at the gaps
`g = chartU E x` of the point `x = boxX bx y` of the box -/
def BoxRefuted (order : List Nat) (E : Array (Array Nat)) (bx : Box) : Prop :=
  ∀ (q : Nat → ℝ) (y : Fin 3 → ℝ), (∀ j, 0 < y j ∧ y j < 1) →
    ¬ ∀ e ∈ bx.entries, TermPos (bx.term e) (termR order I4 (chartU E (boxX bx y)) q (bx.term e))

/-- a case by charts: (1) every chart has an exponent matrix `E = chartE par` and every box of it is refuted;
(2) for every quadric `q`, an open set `U` of gap vectors `g > 0`, closed under positive scaling, at each of which every
term of every box of every chart is positive (non-negative for `R`, `S`) is empty.  (The gap vectors of the realizations
of the case with a given quadric form such a set: the conditions are open, `t g` gives the same sixth plane, and the
terms are valid constraints of the case.) -/
def BCaseRefuted (cs : BCase) : Prop :=
  (∀ ch ∈ cs.charts, ∃ E, chartE ch.par = some E ∧ ∀ bx ∈ ch.boxes, BoxRefuted cs.order E bx) ∧
  ∀ (q : Nat → ℝ) (U : Set (Fin 4 → ℝ)), IsOpen U → (∀ g ∈ U, ∀ t, 0 < g t) →
    (∀ g ∈ U, ∀ s : ℝ, 0 < s → (fun t => s * g t) ∈ U) →
    (∀ g ∈ U, ∀ ch ∈ cs.charts, ∀ bx ∈ ch.boxes, ∀ e ∈ bx.entries,
      TermPos (bx.term e) (termR cs.order I4 g q (bx.term e))) → U = ∅

/-- every case by charts with plain box identities (`status = 1`), in every gauge of the file, is refuted -/
def BCertRefuted (c : BCert) : Prop := ∀ p ∈ c.parts, ∀ cs ∈ p.cases, cs.status = 1 → BCaseRefuted cs

/-- on the cone `I4` the terms are the terms at the gap vector itself (`gN g`): the statements for cases by charts
(`termR order I4 g`) and by cones (`termG order (gN g)`) are about the same values -/
theorem termR_I4 (order : List Nat) (g : Fin 4 → ℝ) (q : Nat → ℝ) (t : Term) :
    termR order I4 g q t = termG order (gN g) q t := by
  unfold termR
  congr 1
  rw [gapR_eq_gN I4 rfl g]
  congr 1
  funext t
  fin_cases t <;> simp [gapR, I4, Array.getD]

theorem checkBox_box (order : List Nat) (E : Array (Array Nat)) (bx : Box) (h : checkBox order E bx = true) (j : Fin 3) :
    valQ (bx.loQ j) < valQ (bx.hiQ j) ∧ (0 : ℝ) < (bx.d.getD j 1 : ℝ) := by
  unfold checkBox at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hb3⟩, hd3⟩, _⟩, hb⟩, hd⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hbj : (0 : ℝ) < bx.b.getD j 0 := by exact_mod_cast (by simpa using arr_all_getD _ _ hb j (by omega))
  have hdj : (0 : ℝ) < bx.d.getD j 1 := by
    have := arr_all_getD _ _ hd j (by omega)
    have e : bx.d.getD j 1 = bx.d.getD j 0 := by simp [Array.getD, show (j : Nat) < bx.d.size by omega]
    rw [e]; exact_mod_cast (by simpa using this)
  refine ⟨?_, hdj⟩
  unfold valQ Box.loQ Box.hiQ
  push_cast
  rw [div_lt_div_iff_of_pos_right hdj]
  linarith

theorem UMono.eval_var_smul (g : Fin 4 → ℝ) (s : ℝ) (b : Nat) :
    (UMono.var b).eval (fun t => s * g t) = s * (UMono.var b).eval g := by
  rcases b with _ | _ | _ | b <;> simp [UMono.var, UMono.eval]

theorem mem_chartNodes (par : Array Int) (n : Nat) (h : n ∈ chartNodes par) : n < 4 ∧ par.getD n 0 ≠ -1 := by
  unfold chartNodes at h
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, ne_eq] at h
  exact h

theorem parOk_lt (par : Array Int) (h : parOk par = true) (a : Nat) (ha : a < 4) (hne : par.getD a 0 ≠ -1) :
    (par.getD a 0).toNat < 4 ∧ ((par.getD a 0).toNat : Int) = par.getD a 0 := by
  unfold parOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have := h.2 a (List.mem_range.mpr ha)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h1 | ⟨h1, h2⟩
  · exact absurd h1 hne
  · exact ⟨by omega, by omega⟩

/-- **The case-level statement for charts**: an open, scale-invariant set of gap vectors at which all terms of all boxes
are positive is empty -/
theorem checkBCase_open (cs : BCase) (h : checkBCase cs = true) (q : Nat → ℝ) (U : Set (Fin 4 → ℝ)) (hU : IsOpen U)
    (hpos : ∀ g ∈ U, ∀ t, 0 < g t) (hscale : ∀ g ∈ U, ∀ s : ℝ, 0 < s → (fun t => s * g t) ∈ U)
    (hterms : ∀ g ∈ U, ∀ ch ∈ cs.charts, ∀ bx ∈ ch.boxes, ∀ e ∈ bx.entries,
      TermPos (bx.term e) (termR cs.order I4 g q (bx.term e))) : U = ∅ := by
  simp only [checkBCase, Bool.and_eq_true, Array.all_eq_true'] at h
  obtain ⟨⟨_, hcov⟩, hch⟩ := h
  rw [Set.eq_empty_iff_forall_notMem]
  intro g hg
  have hgpos := hpos g hg
  -- a chart in which every gap is below its parent
  obtain ⟨par, hparm, hle⟩ := chartsCover_sound _ hcov (fun b => (UMono.var b).eval g)
  obtain ⟨ch, hchm, rfl⟩ := List.mem_map.mp hparm
  have hchm' : ch ∈ cs.charts := Array.mem_def.mpr hchm
  obtain ⟨⟨hparOk, hcube⟩, hrest⟩ := hch ch hchm'
  split at hrest
  case h_2 => exact absurd hrest (by simp)
  rename_i E hE
  simp only [Bool.and_eq_true, Array.all_eq_true'] at hrest
  obtain ⟨htel, hboxes⟩ := hrest
  -- scale so that the root gap is 1
  have hr0 := UMono.eval_pos g hgpos (UMono.var (chartRoot ch.par))
  set s : ℝ := 1 / (UMono.var (chartRoot ch.par)).eval g with hs
  have hs0 : 0 < s := by positivity
  set g' : Fin 4 → ℝ := fun t => s * g t with hg'
  have hg'U : g' ∈ U := hscale g hg s hs0
  have hg'pos : ∀ t, 0 < g' t := fun t => mul_pos hs0 (hgpos t)
  -- the chart point of g' gives back g'
  set x := chartX ch.par g' with hx
  have hphi : chartU E x = g' := by
    funext a
    rw [hx, chartU_chartX ch.par E htel g' hg'pos a, hg', UMono.eval_var_smul, hs]
    field_simp
  -- x lies in the closed unit cube
  have htel' := htel
  unfold telescopeOk at htel'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htel'
  have hlen := htel'.1
  have hx01 : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
    intro j
    have hn : (chartNodes ch.par).getD j 0 ∈ chartNodes ch.par := getD_mem_of_lt _ _ _ (by omega)
    obtain ⟨hn4, hnr⟩ := mem_chartNodes _ _ hn
    obtain ⟨hp4, _⟩ := parOk_lt ch.par hparOk _ hn4 hnr
    have h1 := hle _ hn4 hnr hp4
    have a1 := UMono.eval_pos g' hg'pos (UMono.var ((chartNodes ch.par).getD j 0))
    have a2 := UMono.eval_pos g' hg'pos (UMono.var (chartParent ch.par j))
    simp only [hx, chartX]
    refine ⟨(div_pos a1 a2).le, ?_⟩
    rw [div_le_one a2, hg', UMono.eval_var_smul, UMono.eval_var_smul]
    exact mul_le_mul_of_nonneg_left h1 hs0.le
  -- a closed box containing x
  obtain ⟨bx, hbx, hin⟩ := coversCube_sound ch.boxes hcube x hx01
  have hbox := hboxes bx hbx
  have hlh := checkBox_box cs.order E bx hbox
  -- move x into the open box, staying in the preimage of U
  have hcont : Continuous (chartU E : (Fin 3 → ℝ) → (Fin 4 → ℝ)) := by
    apply continuous_pi; intro a; unfold chartU; fun_prop
  have hxU : x ∈ (chartU E) ⁻¹' U := by rw [Set.mem_preimage, hphi]; exact hg'U
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) x hxU
  set c : Fin 3 → ℝ := fun j => (valQ (bx.loQ j) + valQ (bx.hiQ j)) / 2 with hc
  set δ : ℝ := min (1 / 2) (ε / (2 * (dist c x + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by have := dist_nonneg (x := c) (y := x); positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set x' : Fin 3 → ℝ := fun j => x j + δ * (c j - x j) with hx'
  have hdist : dist x' x < ε := by
    have hle' : dist x' x ≤ δ * dist c x := by
      apply (dist_pi_le_iff (by positivity)).mpr
      intro j
      rw [hx', Real.dist_eq, show x j + δ * (c j - x j) - x j = δ * (c j - x j) by ring, abs_mul,
        abs_of_pos hδ0, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist c x j) hδ0.le
    have h2 : δ * dist c x ≤ ε / (2 * (dist c x + 1)) * dist c x :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
    have h3 : ε / (2 * (dist c x + 1)) * dist c x < ε := by
      have hd := dist_nonneg (x := c) (y := x)
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hx'U : chartU E x' ∈ U := hball (Metric.mem_ball.mpr hdist)
  -- the point of the box: y = (x' - lo) / (hi - lo)
  set y : Fin 3 → ℝ := fun j => (x' j - valQ (bx.loQ j)) / (valQ (bx.hiQ j) - valQ (bx.loQ j)) with hy
  have hy01 : ∀ j, 0 < y j ∧ y j < 1 := by
    intro j
    obtain ⟨hl, hh⟩ := hin j
    have hlt := (hlh j).1
    have hcl : valQ (bx.loQ j) < c j := by simp only [hc]; linarith
    have hch' : c j < valQ (bx.hiQ j) := by simp only [hc]; linarith
    have h1 : valQ (bx.loQ j) < x' j := by simp only [hx']; nlinarith
    have h2 : x' j < valQ (bx.hiQ j) := by simp only [hx']; nlinarith
    simp only [hy]
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  have hyx : boxX bx y = x' := by
    funext j
    rw [boxX_eq bx y j (hlh j).2.ne']
    have hne : valQ (bx.hiQ j) - valQ (bx.loQ j) ≠ 0 := (sub_pos.mpr (hlh j).1).ne'
    simp only [hy]
    field_simp
    ring
  apply checkBox_sound cs.order E bx hbox q y hy01
  rw [hyx]
  exact hterms _ hx'U ch hchm' bx hbx

theorem checkBCase_sound (cs : BCase) (h : checkBCase cs = true) : BCaseRefuted cs := by
  refine ⟨?_, fun q U hU hpos hscale hterms => checkBCase_open cs h q U hU hpos hscale hterms⟩
  simp only [checkBCase, Bool.and_eq_true, Array.all_eq_true'] at h
  obtain ⟨_, hch⟩ := h
  intro ch hc
  obtain ⟨_, hrest⟩ := hch ch hc
  split at hrest
  · rename_i E hE
    simp only [Bool.and_eq_true, Array.all_eq_true'] at hrest
    exact ⟨E, hE, fun bx hbx q y hy => checkBox_sound cs.order E bx (hrest.2 bx hbx) q y hy⟩
  · exact absurd hrest (by simp)

theorem checkBCert_sound (c : BCert) (h : checkBCert c = true) : BCertRefuted c := by
  intro p hp cs hcs hk
  simp only [checkBCert, Array.all_eq_true'] at h
  have := h p hp cs hcs
  simp only [hk, bne_self_eq_false, Bool.false_or] at this
  exact checkBCase_sound cs this

/-- **The theorem used for every certificate by charts**: the check of the string succeeds, so it encodes box data all of
whose cases with plain box identities are refuted. -/
theorem checkBStr_sound (s : String) (h : checkBStr s = true) : ∃ c, bparse s = some c ∧ BCertRefuted c := by
  unfold checkBStr at h
  split at h
  · rename_i c hc; exact ⟨c, hc, checkBCert_sound c h⟩
  · exact absurd h (by simp)

end BCertificate

end ProdCert
