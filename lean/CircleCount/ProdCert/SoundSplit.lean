import CircleCount.ProdCert.SoundBox
import ProdCheck.Split

/-!
# Soundness of the tree certificates of chart boxes (split, cut, flip)

* `checkBoxF_sound`: the identity of a box, for any terms `FX` written in the box
  coordinates; `checkPBox_sound`: a box of a polynomial chart `x = X(w)` (below a `flip`);
* `checkMNode_sound`, `checkPNode_sound`: a checked tree on the region `[lo, hi]` of a
  monomial chart (gaps `w^M`) or a polynomial chart (gaps `X(w)^E`): no open set of points
  `w` at which all terms of all leaf boxes are positive meets the open region;
* `checkSCase_open`: the case-level statement of `checkBCase_open` for cases whose chart
  boxes may carry trees;
* `checkSStr_sound`: the corollary for the string of a data module;
  `checkSTreeStr_sound`: one chart box.

The argument for a tree: let `W` be an open set of points of the region's coordinates at
which all terms of the leaves are positive, and `w ∈ W` in the open region.  A
`split [a, b]` moves `w` (inside `W` and the region) so that `w_a ≠ w_b`; if `w_s < w_l`,
the point `v` with `v_s = w_s / w_l` (other coordinates kept) lies in the open region of
the child and is mapped to `w`.  A `cut` moves `w` off the cut plane.  A `flip` maps `w`
to its reflection.  At the leaves the closed boxes cover the region, `w` is moved into the
open box (inside `W`), and the identity of the box excludes it.
-/

set_option linter.style.longLine false

namespace ProdCert

open UPoly

/-! ### Polynomial charts -/

section PolyEval

variable {R : Type*} [Field R]

/-- the point `x = X(w)` of a polynomial chart -/
def Xeval (X : Array UPoly) (w : Fin 3 → R) : Fin 3 → R := fun j => UPoly.eval (pt3 w) (X.getD j.val [])

theorem pt3_0 (w : Fin 3 → R) : pt3 w 0 = w 0 := rfl
theorem pt3_1 (w : Fin 3 → R) : pt3 w 1 = w 1 := rfl
theorem pt3_2 (w : Fin 3 → R) : pt3 w 2 = w 2 := rfl
theorem pt3_3 (w : Fin 3 → R) : pt3 w 3 = 1 := rfl

theorem UMono.eval_pt3 (w : Fin 3 → R) (m : UMono) : m.eval (pt3 w) = w 0 ^ m.e0 * w 1 ^ m.e1 * w 2 ^ m.e2 := by
  simp only [UMono.eval, pt3_0, pt3_1, pt3_2, pt3_3, one_pow, mul_one]

theorem UMono.eval_var_pt3 (w : Fin 3 → R) (j : Fin 3) : (UMono.var j.val).eval (pt3 w) = w j := by
  fin_cases j <;> simp [UMono.var, UMono.eval_pt3]

theorem UMono.eval_var_pt3' (w : Fin 3 → R) (s : Nat) (hs : s < 3) : (UMono.var s).eval (pt3 w) = w ⟨s, hs⟩ :=
  UMono.eval_var_pt3 w ⟨s, hs⟩

theorem eval_compP (w : Fin 3 → R) (p : UPoly) (Y : Array UPoly) :
    UPoly.eval (pt3 w) (compP p Y) = UPoly.eval (pt3 (Xeval Y w)) p := by
  unfold compP
  rw [eval_norm]
  induction p with
  | nil => simp [List.flatMap]
  | cons m p ih =>
    rw [List.flatMap_cons, eval_append, ih, eval_cons, eval_smul, mul3_eval, eval_powP, eval_powP, eval_powP,
      UMono.eval_pt3]
    simp only [Xeval, Fin.val_zero, Fin.val_one, Fin.val_two]

theorem Xeval_composeX (X Y : Array UPoly) (w : Fin 3 → R) : Xeval (composeX X Y) w = Xeval X (Xeval Y w) := by
  funext j
  simp only [Xeval, composeX]
  rw [getD_ofFn _ _ _ j.isLt, eval_compP]

theorem Xeval_flipY (b : Nat) (w : Fin 3 → R) (j : Fin 3) :
    Xeval (flipY b) w j = if j.val = b then 1 - w j else w j := by
  simp only [Xeval, flipY]
  rw [getD_ofFn _ _ _ j.isLt]
  split_ifs with h
  · subst h
    simp only [eval_cons, eval_nil, UMono.eval_one, UMono.eval_var_pt3]
    push_cast; ring
  · simp only [varP, eval_cons, eval_nil, UMono.eval_var_pt3]
    push_cast; ring

theorem Xeval_splitY (s l : Nat) (hs : s < 3) (hl : l < 3) (w : Fin 3 → R) (j : Fin 3) :
    Xeval (splitY s l) w j = if j.val = s then w ⟨s, hs⟩ * w ⟨l, hl⟩ else w j := by
  simp only [Xeval, splitY]
  rw [getD_ofFn _ _ _ j.isLt]
  split_ifs with h
  · simp only [eval_cons, eval_nil, UMono.eval_mul]
    rw [UMono.eval_var_pt3' w s hs, UMono.eval_var_pt3' w l hl]
    push_cast; ring
  · simp only [varP, eval_cons, eval_nil, UMono.eval_var_pt3]
    push_cast; ring

/-- the exponent matrix after a split: the gaps of the chart `M` at the point `w` with `w_s` replaced by `w_s w_l` -/
theorem chartU_splitM (M : Array (Array Nat)) (s l : Nat) (hs : s < 3) (hl : l < 3) (hsl : s ≠ l) (w : Fin 3 → R) :
    chartU (splitM M s l) w = chartU M (Xeval (splitY s l) w) := by
  funext a
  simp only [chartU, splitM]
  rw [getD_ofFn _ _ _ a.isLt, getD_ofFn _ _ _ (by norm_num : 0 < 3), getD_ofFn _ _ _ (by norm_num : 1 < 3),
    getD_ofFn _ _ _ (by norm_num : 2 < 3)]
  rw [Xeval_splitY s l hs hl w 0, Xeval_splitY s l hs hl w 1, Xeval_splitY s l hs hl w 2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  interval_cases s <;> interval_cases l <;> first
    | exact absurd rfl hsl
    | (simp +decide only [add_zero, pow_add, mul_pow, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)

end PolyEval

/-! ### Continuity -/

section Continuity

theorem continuous_pt3_apply (j : Fin 4) : Continuous fun w : Fin 3 → ℝ => pt3 w j := by
  unfold pt3
  by_cases h : j.val < 3
  · simp only [h, dite_true]; exact continuous_apply _
  · simp only [h, dite_false]; exact continuous_const

theorem continuous_UMono_eval (m : UMono) : Continuous fun w : Fin 3 → ℝ => m.eval (pt3 w) := by
  unfold UMono.eval
  have h0 := continuous_pt3_apply 0
  have h1 := continuous_pt3_apply 1
  have h2 := continuous_pt3_apply 2
  have h3 := continuous_pt3_apply 3
  exact (((h0.pow _).mul (h1.pow _)).mul (h2.pow _)).mul (h3.pow _)

theorem continuous_UPoly_eval (p : UPoly) : Continuous fun w : Fin 3 → ℝ => UPoly.eval (pt3 w) p := by
  induction p with
  | nil => simp only [eval_nil]; exact continuous_const
  | cons a p ih => simp only [eval_cons]; exact (continuous_const.mul (continuous_UMono_eval a.1)).add ih

theorem continuous_Xeval (X : Array UPoly) : Continuous (Xeval (R := ℝ) X) := by
  apply continuous_pi; intro j; exact continuous_UPoly_eval _

theorem continuous_chartU (E : Array (Array Nat)) : Continuous (chartU E : (Fin 3 → ℝ) → (Fin 4 → ℝ)) := by
  apply continuous_pi; intro a; unfold chartU; fun_prop

end Continuity

/-! ### The terms of a box of a polynomial chart -/

section PBox

variable {R : Type*} [Field R]

/-- the 55 polynomials of `substG` evaluate to the terms at the point `X(w)` -/
theorem qeval_substG (X : Array UPoly) (deg : UMono) (l : List (Nat × UMono × Int)) (q : Nat → R) (w : Fin 3 → R)
    (hl : ∀ z ∈ l, z.1 < 55 ∧ z.2.1.e0 ≤ deg.e0 ∧ z.2.1.e1 ≤ deg.e1 ∧ z.2.1.e2 ≤ deg.e2) :
    qeval q (pt3 w) (substG X deg l) = flatEval q (pt3 (Xeval X w)) l := by
  unfold substG
  simp only
  have hq : ∀ F : Array UPoly, qeval q (pt3 w) F = vsum (fun n => q (qqA n) * q (qqB n)) (pt3 w) 55 F := by
    intro F; unfold qeval vsum evalV; rw [listSum_range]
  rw [hq, vsum_map_norm, vsum_foldl _ _ _ (fun x => x.1) _ l _ (by simp) (fun z hz => (hl z hz).1),
    vsum_replicate, zero_add, flatEval]
  congr 1
  apply List.map_congr_left
  intro z hz
  obtain ⟨_, h0, h1, h2⟩ := hl z hz
  rw [eval_smul, mul3_eval, getD_ofFn _ _ _ (by omega), getD_ofFn _ _ _ (by omega), getD_ofFn _ _ _ (by omega),
    eval_powP, eval_powP, eval_powP, UMono.eval_pt3]
  simp only [Xeval, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

theorem fst_lt_of_mem_substX (X : Array UPoly) (l : List (Nat × UMono × Int)) (z : Nat × UMono × Int)
    (hz : z ∈ substX X l) : z.1 < 55 :=
  fst_lt_of_mem_flat _ z hz

theorem fst_of_mem_divLow (l : List (Nat × UMono × Int)) (z : Nat × UMono × Int) (hz : z ∈ divLow l) :
    ∃ z' ∈ l, z'.1 = z.1 := by
  unfold divLow at hz
  simp only [List.mem_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  exact ⟨z', hz', rfl⟩

theorem flatEval_substX (X : Array UPoly) (l : List (Nat × UMono × Int)) (q : Nat → R) (w : Fin 3 → R)
    (hl : ∀ z ∈ l, z.1 < 55) : flatEval q (pt3 w) (substX X l) = flatEval q (pt3 (Xeval X w)) l := by
  unfold substX
  rw [flatEval_flat, qeval_substG]
  intro z hz
  obtain ⟨h0, h1, h2, _⟩ := le_flatMax l z hz
  exact ⟨hl z hz, h0, h1, h2⟩

end PBox

/-! ### The identity of a box with given terms -/

section BoxF

theorem pt3_pos (x : Fin 3 → ℝ) (hx : ∀ j, 0 < x j) : ∀ j, 0 < pt3 x j := by
  intro j; unfold pt3; split_ifs
  · exact hx _
  · exact one_pos

/-- the box conditions of `checkBox`: `a ≥ 0`, `b > 0`, `d > 0` give a non-empty open box and positive points -/
theorem box_facts (bx : Box) (hb3 : bx.b.size = 3) (hd3 : bx.d.size = 3) (hb : bx.b.all (0 < ·) = true)
    (hd : bx.d.all (0 < ·) = true) (j : Fin 3) :
    valQ (bx.loQ j) < valQ (bx.hiQ j) ∧ (0 : ℝ) < (bx.d.getD j 1 : ℝ) := by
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

theorem boxX_pos (bx : Box) (ha3 : bx.a.size = 3) (hb3 : bx.b.size = 3) (hd3 : bx.d.size = 3)
    (ha : bx.a.all (0 ≤ ·) = true) (hb : bx.b.all (0 < ·) = true) (hd : bx.d.all (0 < ·) = true)
    (y : Fin 3 → ℝ) (hy : ∀ j, 0 < y j ∧ y j < 1) (j : Fin 3) : 0 < boxX bx y j := by
  have h1 : (0 : ℝ) ≤ bx.a.getD j 0 := by exact_mod_cast (by simpa using arr_all_getD _ _ ha j (by omega))
  have h2 : (0 : ℝ) < bx.b.getD j 0 := by exact_mod_cast (by simpa using arr_all_getD _ _ hb j (by omega))
  have h3 : (0 : ℝ) < bx.d.getD j 1 := (box_facts bx hb3 hd3 hb hd j).2
  unfold boxX
  have := (hy j).1
  positivity

theorem checkBoxF_box (FX : Array (List (Nat × UMono × Int))) (bx : Box) (h : checkBoxF FX bx = true) (j : Fin 3) :
    valQ (bx.loQ j) < valQ (bx.hiQ j) ∧ (0 : ℝ) < (bx.d.getD j 1 : ℝ) := by
  unfold checkBoxF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hb3⟩, hd3⟩, _⟩, hb⟩, hd⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact box_facts bx hb3 hd3 hb hd j

/-- **The identity of a box, for terms `FX` given in the box coordinates.**  If `checkBoxF FX bx = true` and the value
`val t` of every term is a positive multiple of the polynomial `FX t` at the point of the box, then the values cannot
all be positive (non-negative for `R`, `S`). -/
theorem checkBoxF_sound (FX : Array (List (Nat × UMono × Int))) (bx : Box) (h : checkBoxF FX bx = true)
    (hsize : FX.size = bx.terms.size) (hfst : ∀ t, t < bx.terms.size → ∀ z ∈ FX.getD t [], z.1 < 55)
    (q : Nat → ℝ) (y : Fin 3 → ℝ) (hy : ∀ j, 0 < y j ∧ y j < 1) (val : Nat → ℝ)
    (hval : ∀ t, t < bx.terms.size → ∃ c : ℝ, 0 < c ∧ val t = c * flatEval q (pt3 (boxX bx y)) (FX.getD t [])) :
    ¬ ∀ e ∈ bx.entries, TermPos (bx.term e) (val e.ti) := by
  intro hall
  unfold checkBoxF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hb3⟩, hd3⟩, _⟩, hb⟩, hd⟩, hok⟩, hstrict⟩, hbounds⟩, hzero⟩ := h
  rw [Array.all_eq_true'] at hok
  rw [Array.any_eq_true'] at hstrict
  have hdpos : ∀ j, j < 3 → (0 : ℝ) < (bx.d.getD j 1 : ℝ) := fun j hj => (box_facts bx hb3 hd3 hb hd ⟨j, hj⟩).2
  generalize hdeg : boxDeg FX = deg at hbounds hzero
  generalize hG : boxGs bx deg FX = G at hbounds hzero
  generalize hL : ((bx.lcmDen : Nat) : Int) = L at hok hbounds hzero
  generalize hr : boxRadix bx deg = r at hbounds hzero
  have hPsize := size_boxP bx L
  -- the term `t` in `y`:  V t = K · FX t (at the point of the box)
  set V : Nat → ℝ := fun t => qeval q (pt3 y) (boxG bx deg (FX.getD t [])) with hV
  have hVt : ∀ t, t < bx.terms.size → V t = boxK bx deg * flatEval q (pt3 (boxX bx y)) (FX.getD t []) := by
    intro t ht
    apply qeval_boxG bx deg _ q y (fun j hj => (hdpos j hj).ne')
    intro z hz
    refine ⟨hfst t ht z hz, ?_⟩
    rw [← hdeg]; exact le_boxDeg FX _ (arr_getD_mem FX t [] (by omega)) z hz
  -- the dense array is the sum of the certificate
  have hGt : ∀ t, t < bx.terms.size → G.getD t [] = flat (boxG bx deg (FX.getD t [])) := by
    intro t ht; rw [← hG, boxGs, getD_map _ _ _ _ [] (by omega)]
  rw [boxBounds, List.all_eq_true] at hbounds
  have hbd : ∀ t ∈ List.range (boxP bx L).size, ∀ m ∈ (boxP bx L).getD t [], ∀ z ∈ G.getD t [],
      z.1 < 55 ∧ (z.2.1.mul m.1).lt r = true := by
    intro t ht m hm z hz
    have ht' : t < bx.terms.size := by rw [← hPsize]; exact List.mem_range.mp ht
    have h1 := hbounds t ht
    rw [List.all_eq_true] at h1
    refine ⟨?_, lt_of_le_flatMax _ z hz m.1 r (h1 m hm)⟩
    rw [hGt t ht'] at hz; exact fst_lt_of_mem_flat _ z hz
  have hsum := denseSum_outer q (pt3 y) r (boxP bx L) G (List.range (boxP bx L).size) (Array.replicate (55 * r ^ 4) 0)
    (fun t ht m hm z hz => by
      obtain ⟨h1, h2⟩ := hbd t ht m hm z hz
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
      obtain ⟨h1, h2⟩ := hbd t ht m hm z hz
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
  have hpty : ∀ j, 0 < pt3 y j := pt3_pos y (fun j => (hy j).1)
  have hsign : ∀ e ∈ bx.entries.toList, TermPos (bx.term e) (V e.ti) := by
    intro e he
    have hte := hti e he
    obtain ⟨c, hc, hvc⟩ := hval e.ti hte
    have h3 := hall e (Array.mem_def.mpr he)
    rw [hvc] at h3
    rw [hVt e.ti hte]
    unfold TermPos at h3 ⊢
    split_ifs at h3 ⊢
    · exact mul_pos hK (pos_of_mul_pos_right h3 hc.le)
    · exact mul_nonneg hK.le (nonneg_of_mul_nonneg_right h3 hc)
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

/-- **Soundness of the box check in a polynomial chart.**  If `checkPBox order E X bx = true`, there is no quadric `q`
and no `y ∈ (0,1)³` with `X(w) > 0` at the point `w = boxX bx y` such that every term of the certificate is positive
(non-negative for `R`, `S`) at the gaps `g = X(w)^E`. -/
theorem checkPBox_sound (order : List Nat) (E : Array (Array Nat)) (X : Array UPoly) (bx : Box)
    (h : checkPBox order E X bx = true) (q : Nat → ℝ) (y : Fin 3 → ℝ) (hy : ∀ j, 0 < y j ∧ y j < 1)
    (hX : ∀ j, 0 < Xeval X (boxX bx y) j) :
    ¬ ∀ e ∈ bx.entries, TermPos (bx.term e) (termR order I4 (chartU E (Xeval X (boxX bx y))) q (bx.term e)) := by
  have hw : ∀ j, 0 < boxX bx y j := by
    have h' := h
    unfold checkPBox checkBoxF at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha3, hb3⟩, hd3⟩, ha⟩, hb⟩, hd⟩, _⟩, _⟩, _⟩, _⟩ := h'
    exact boxX_pos bx ha3 hb3 hd3 ha hb hd y hy
  have hFX : ∀ t, t < bx.terms.size → (pboxFX order E X bx).getD t [] =
      divLow (substX X (divLow (chartFlat E (termP (xCache order I4) (bx.terms.getD t default))))) := by
    intro t ht; rw [pboxFX, getD_map _ _ _ _ default ht]
  have := checkBoxF_sound (pboxFX order E X bx) bx h (by simp [pboxFX]) ?_ q y hy
    (fun t => termR order I4 (chartU E (Xeval X (boxX bx y))) q (bx.terms.getD t default)) ?_
  · exact this
  · intro t ht z hz
    rw [hFX t ht] at hz
    obtain ⟨z', hz', he⟩ := fst_of_mem_divLow _ z hz
    rw [← he]; exact fst_lt_of_mem_substX _ _ z' hz'
  · intro t ht
    rw [hFX t ht]
    show ∃ c : ℝ, 0 < c ∧ termR order I4 (chartU E (Xeval X (boxX bx y))) q (bx.terms.getD t default) = c * _
    rw [← qeval_termP]
    generalize termP (xCache order I4) (bx.terms.getD t default) = F
    have hl : ∀ z ∈ divLow (chartFlat E F), z.1 < 55 := fun z hz => fst_lt_of_mem_divLow_chartFlat E F z hz
    refine ⟨(flatMin (chartFlat E F) (flatMax (chartFlat E F))).eval (pt3 (Xeval X (boxX bx y))) *
      (flatMin (substX X (divLow (chartFlat E F))) (flatMax (substX X (divLow (chartFlat E F))))).eval (pt3 (boxX bx y)),
      ?_, ?_⟩
    · exact mul_pos (UMono.eval_pos _ (pt3_pos _ hX) _) (UMono.eval_pos _ (pt3_pos _ hw) _)
    · rw [← flatEval_chartFlat, flatEval_divLow q (pt3 (Xeval X (boxX bx y))) (chartFlat E F),
        ← flatEval_substX X (divLow (chartFlat E F)) q (boxX bx y) hl,
        flatEval_divLow q (pt3 (boxX bx y)) (substX X (divLow (chartFlat E F)))]
      ring

end BoxF

/-! ### Regions -/

section Regions

/-- the open region `lo < w < hi` -/
def inReg (lo hi : Array (Int × Int)) (w : Fin 3 → ℝ) : Prop :=
  ∀ j : Fin 3, valQ (rget lo j.val) < w j ∧ w j < valQ (rget hi j.val)

theorem isOpen_inReg (lo hi : Array (Int × Int)) : IsOpen {w : Fin 3 → ℝ | inReg lo hi w} := by
  have e : {w : Fin 3 → ℝ | inReg lo hi w} =
      ⋂ j : Fin 3, ({w : Fin 3 → ℝ | valQ (rget lo j.val) < w j} ∩ {w : Fin 3 → ℝ | w j < valQ (rget hi j.val)}) := by
    ext w; simp [inReg]
  rw [e]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const (continuous_apply j)).inter (isOpen_lt (continuous_apply j) continuous_const)

theorem rget_rset (r : Array (Int × Int)) (j : Nat) (p : Int × Int) (i : Fin 3) :
    rget (rset r j p) i.val = if i.val = j then p else rget r i.val := by
  unfold rset rget
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [i.isLt]

theorem regOk_spec (lo hi : Array (Int × Int)) (h : regOk lo hi = true) (j : Fin 3) :
    0 < (rget lo j.val).2 ∧ 0 < (rget hi j.val).2 := by
  unfold regOk at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h j.val (List.mem_range.mpr j.isLt)

theorem valQ_num_zero (p : Int × Int) (h : p.1 = 0) : valQ p = 0 := by
  simp [valQ, h]

theorem valQ_qcompl (p : Int × Int) (h : 0 < p.2) : valQ (qcompl p) = 1 - valQ p := by
  unfold valQ qcompl
  have : (p.2 : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  push_cast
  field_simp

theorem valQ_eq_of_qle (p p' : Int × Int) (hp : 0 < p.2) (hp' : 0 < p'.2) (h1 : qle p p' = true) (h2 : qle p' p = true) :
    valQ p = valQ p' := le_antisymm (valQ_le p p' hp hp' h1) (valQ_le p' p hp' hp h2)

/-- `w` in the closed boxes: the grid of a region (as `gridOk_cell`) -/
theorem gridROk_cell (lo hi : Int × Int) (hlo : 0 < lo.2) (hhi : 0 < hi.2) (g : List (Int × Int))
    (h : gridROk lo hi g = true) (x : ℝ) (hx : valQ lo ≤ x ∧ x ≤ valQ hi) :
    ∃ c ∈ cellsQ g, valQ c.1 ≤ x ∧ x ≤ valQ c.2 ∧ 0 < c.1.2 ∧ 0 < c.2.2 := by
  match g, h with
  | a :: b :: rest, h =>
    simp only [gridROk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpos, h0⟩, h1⟩ := h
    have ha : valQ a ≤ x := le_trans (valQ_le a lo (hpos a (by simp)) hlo h0) hx.1
    have hl : x ≤ valQ ((b :: rest).getLast (by simp)) := by
      have hlast := hpos _ (List.mem_cons_of_mem _ (List.getLast_mem (by simp)))
      exact le_trans hx.2 (valQ_le hi _ hhi hlast h1)
    obtain ⟨c, hc, hc1, hc2⟩ := cells_ivt x a (b :: rest) (by simp) ha hl
    obtain ⟨m1, m2⟩ := mem_cellsQ _ c hc
    exact ⟨c, hc, hc1, hc2, hpos _ m1, hpos _ m2⟩

/-- **The closed boxes cover the closed region.** -/
theorem coversRegion_sound (boxes : Array Box) (lo hi : Array (Int × Int)) (h : coversRegion boxes lo hi = true)
    (x : Fin 3 → ℝ) (hx : ∀ j : Fin 3, valQ (rget lo j.val) ≤ x j ∧ x j ≤ valQ (rget hi j.val)) :
    ∃ bx ∈ boxes, ∀ j : Fin 3, valQ (bx.loQ j) ≤ x j ∧ x j ≤ valQ (bx.hiQ j) := by
  unfold coversRegion at h
  simp only [Bool.and_eq_true, List.all_eq_true, Array.all_eq_true', Array.any_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hreg, g0⟩, g1⟩, g2⟩, hd⟩, hc⟩ := h
  have r0 := regOk_spec lo hi hreg 0
  have r1 := regOk_spec lo hi hreg 1
  have r2 := regOk_spec lo hi hreg 2
  obtain ⟨c0, hc0, l0, u0, p0, q0⟩ := gridROk_cell _ _ r0.1 r0.2 _ g0 (x 0) (hx 0)
  obtain ⟨c1, hc1, l1, u1, p1, q1⟩ := gridROk_cell _ _ r1.1 r1.2 _ g1 (x 1) (hx 1)
  obtain ⟨c2, hc2, l2, u2, p2, q2⟩ := gridROk_cell _ _ r2.1 r2.2 _ g2 (x 2) (hx 2)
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

/-- an open set that contains a point of a closed box with non-empty interior contains a point of the open box -/
theorem exists_mem_open_box {W : Set (Fin 3 → ℝ)} (hW : IsOpen W) {x : Fin 3 → ℝ} (hx : x ∈ W)
    (lo hi : Fin 3 → ℝ) (hlh : ∀ j, lo j < hi j) (hin : ∀ j, lo j ≤ x j ∧ x j ≤ hi j) :
    ∃ x' ∈ W, ∀ j, lo j < x' j ∧ x' j < hi j := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW x hx
  set c : Fin 3 → ℝ := fun j => (lo j + hi j) / 2 with hc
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
  refine ⟨x', hball (Metric.mem_ball.mpr hdist), fun j => ?_⟩
  obtain ⟨hl, hh⟩ := hin j
  have hlt := hlh j
  have hcl : lo j < c j := by simp only [hc]; linarith
  have hch : c j < hi j := by simp only [hc]; linarith
  constructor
  · simp only [hx']; nlinarith
  · simp only [hx']; nlinarith

/-- a point of the open box is the point of the box at some `y ∈ (0,1)³` -/
theorem exists_box_y (bx : Box) (hlh : ∀ j : Fin 3, valQ (bx.loQ j) < valQ (bx.hiQ j) ∧ (0 : ℝ) < (bx.d.getD j 1 : ℝ))
    (x : Fin 3 → ℝ) (hx : ∀ j : Fin 3, valQ (bx.loQ j) < x j ∧ x j < valQ (bx.hiQ j)) :
    ∃ y : Fin 3 → ℝ, (∀ j, 0 < y j ∧ y j < 1) ∧ boxX bx y = x := by
  refine ⟨fun j => (x j - valQ (bx.loQ j)) / (valQ (bx.hiQ j) - valQ (bx.loQ j)), fun j => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hx j
    have := (hlh j).1
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  · funext j
    rw [boxX_eq bx _ j (hlh j).2.ne']
    have hne : valQ (bx.hiQ j) - valQ (bx.loQ j) ≠ 0 := (sub_pos.mpr (hlh j).1).ne'
    field_simp
    ring

/-- a point of an open set can be moved inside it so that one coordinate avoids a given value -/
theorem exists_coord_ne {O : Set (Fin 3 → ℝ)} (hO : IsOpen O) {w : Fin 3 → ℝ} (hw : w ∈ O) (a : Fin 3) (c : ℝ) :
    ∃ w' ∈ O, w' a ≠ c ∧ ∀ j, j ≠ a → w' j = w j := by
  by_cases h : w a = c
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO w hw
    refine ⟨Function.update w a (w a + ε / 2), hball ?_, ?_, fun j hj => Function.update_of_ne hj _ _⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      by_cases hj : j = a
      · subst hj
        rw [Function.update_self, Real.dist_eq, show w j + ε / 2 - w j = ε / 2 by ring, abs_of_pos (half_pos hε)]
        linarith
      · rw [Function.update_of_ne hj, dist_self]; exact hε
    · rw [Function.update_self]; linarith
  · exact ⟨w, hw, h, fun _ _ => rfl⟩

theorem inReg_boxLo (bx : Box) (w : Fin 3 → ℝ) :
    inReg (boxLo bx) (boxHi bx) w ↔ ∀ j : Fin 3, valQ (bx.loQ j) < w j ∧ w j < valQ (bx.hiQ j) := by
  unfold inReg rget boxLo boxHi
  simp only [getD_ofFn _ _ _ (Fin.isLt _)]

/-- the split step: a point of the open region with `w_s < w_l` comes from the open region of the child `s, l` -/
theorem split_step (lo hi : Array (Int × Int)) (s l : Nat) (hs : s < 3) (hl : l < 3) (hsl : s ≠ l)
    (hlo_s : (rget lo s).1 = 0) (w : Fin 3 → ℝ) (hin : inReg lo hi w)
    (hlt : w ⟨s, hs⟩ < w ⟨l, hl⟩) :
    ∃ v : Fin 3 → ℝ, Xeval (splitY s l) v = w ∧ inReg lo (rset hi s qone) v := by
  have hws : 0 < w ⟨s, hs⟩ := by
    have := (hin ⟨s, hs⟩).1; rwa [show (⟨s, hs⟩ : Fin 3).val = s from rfl, valQ_num_zero _ hlo_s] at this
  have hwl : 0 < w ⟨l, hl⟩ := lt_trans hws hlt
  refine ⟨fun j => if j.val = s then w ⟨s, hs⟩ / w ⟨l, hl⟩ else w j, ?_, ?_⟩
  · funext j
    rw [Xeval_splitY s l hs hl]
    by_cases hj : j.val = s
    · have hj' : j = ⟨s, hs⟩ := Fin.ext hj
      subst hj'
      simp only [ite_true, Ne.symm hsl, ite_false]
      field_simp
    · simp only [hj, ite_false]
  · intro j
    rw [rget_rset]
    by_cases hj : j.val = s
    · have hj' : j = ⟨s, hs⟩ := Fin.ext hj
      subst hj'
      simp only [ite_true]
      rw [valQ_num_zero _ hlo_s]
      refine ⟨div_pos hws hwl, ?_⟩
      rw [div_lt_iff₀ hwl]
      simp [valQ, qone]; linarith
    · simp only [hj, ite_false]
      exact hin j

/-- the cut step: a point of the open region off the cut plane lies in the open region of a child -/
theorem cut_step (lo hi : Array (Int × Int)) (a : Nat) (ha : a < 3) (c : Int × Int) (w : Fin 3 → ℝ) (hin : inReg lo hi w) :
    (w ⟨a, ha⟩ < valQ c → inReg lo (rset hi a c) w) ∧ (valQ c < w ⟨a, ha⟩ → inReg (rset lo a c) hi w) := by
  constructor
  · intro hlt j
    rw [rget_rset]
    by_cases hj : j.val = a
    · rw [ite_eq_left hj]
      have hj' : j = ⟨a, ha⟩ := Fin.ext hj
      refine ⟨(hin j).1, ?_⟩
      rw [hj']; exact hlt
    · rw [ite_eq_right hj]; exact hin j
  · intro hgt j
    rw [rget_rset]
    by_cases hj : j.val = a
    · rw [ite_eq_left hj]
      have hj' : j = ⟨a, ha⟩ := Fin.ext hj
      refine ⟨?_, (hin j).2⟩
      rw [hj']; exact hgt
    · rw [ite_eq_right hj]; exact hin j

/-- the flip step: the reflection of a point of the open region lies in the reflected open region -/
theorem flip_step (lo hi : Array (Int × Int)) (b : Nat) (hreg : regOk lo hi = true) (w : Fin 3 → ℝ)
    (hin : inReg lo hi w) :
    inReg (rset lo b (qcompl (rget hi b))) (rset hi b (qcompl (rget lo b))) (Xeval (flipY b) w) ∧
      Xeval (flipY b) (Xeval (flipY b) w) = w := by
  constructor
  · intro j
    rw [rget_rset, rget_rset, Xeval_flipY]
    by_cases hj : j.val = b
    · simp only [hj, ite_true]
      have r := regOk_spec lo hi hreg j
      rw [← hj, valQ_qcompl _ r.2, valQ_qcompl _ r.1]
      obtain ⟨h1, h2⟩ := hin j
      constructor <;> linarith
    · simp only [hj, ite_false]; exact hin j
  · funext j
    rw [Xeval_flipY, Xeval_flipY]
    by_cases hj : j.val = b
    · simp only [hj, ite_true]; ring
    · simp only [hj, ite_false]

end Regions

/-! ### Trees -/

section Trees

/-- all terms of the boxes `bs` are positive (non-negative for `R`, `S`) at the gaps `g` -/
def BoxesPos (order : List Nat) (q : Nat → ℝ) (bs : List Box) (g : Fin 4 → ℝ) : Prop :=
  ∀ bx ∈ bs, ∀ e ∈ bx.entries, TermPos (bx.term e) (termR order I4 g q (bx.term e))

theorem BoxesPos.left {order : List Nat} {q : Nat → ℝ} {l1 l2 : List Box} {g : Fin 4 → ℝ}
    (h : BoxesPos order q (l1 ++ l2) g) : BoxesPos order q l1 g :=
  fun bx hbx => h bx (List.mem_append_left _ hbx)

theorem BoxesPos.right {order : List Nat} {q : Nat → ℝ} {l1 l2 : List Box} {g : Fin 4 → ℝ}
    (h : BoxesPos order q (l1 ++ l2) g) : BoxesPos order q l2 g :=
  fun bx hbx => h bx (List.mem_append_right _ hbx)

theorem regSplitOk_spec (lo hi : Array (Int × Int)) (a b : Nat) (h : regSplitOk lo hi a b = true) :
    a < 3 ∧ b < 3 ∧ a ≠ b ∧ (rget lo a).1 = 0 ∧ (rget lo b).1 = 0 := by
  unfold regSplitOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

theorem regCutOk_spec (lo hi : Array (Int × Int)) (a : Nat) (c : Int × Int) (h : regCutOk lo hi a c = true) : a < 3 := by
  unfold regCutOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem regFlipOk_spec (lo hi : Array (Int × Int)) (b : Nat) (h : regFlipOk lo hi b = true) :
    b < 3 ∧ ∀ j : Fin 3, qle qzero (rget lo j.val) = true := by
  unfold regFlipOk regNonneg at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun j => h.2 j.val (List.mem_range.mpr j.isLt)⟩

/-- the points of the open region of a reflection are positive (the region lies in `[0, ∞)³`) -/
theorem inReg_pos (lo hi : Array (Int × Int)) (hreg : regOk lo hi = true) (hnn : ∀ j : Fin 3, qle qzero (rget lo j.val) = true)
    (w : Fin 3 → ℝ) (hin : inReg lo hi w) (j : Fin 3) : 0 < w j := by
  have h0 : valQ qzero ≤ valQ (rget lo j.val) := valQ_le _ _ (by simp [qzero]) (regOk_spec lo hi hreg j).1 (hnn j)
  have : valQ qzero = 0 := by simp [valQ, qzero]
  linarith [(hin j).1]

/-- **A checked tree in a polynomial chart.**  The region `[lo, hi]` of the coordinates `w`, old coordinates `x = X(w)`,
gaps `g = x^E`: no open set of points `w` with `X(w) > 0` at which all terms of all leaves of the tree are positive
meets the open region. -/
theorem checkPNode_sound (order : List Nat) (E : Array (Array Nat)) (q : Nat → ℝ) :
    ∀ (nd : SNode) (X : Array UPoly) (lo hi : Array (Int × Int)), checkPNode order E nd X lo hi = true →
    ∀ W : Set (Fin 3 → ℝ), IsOpen W →
      (∀ w ∈ W, BoxesPos order q nd.leaves (chartU E (Xeval X w)) ∧ ∀ j, 0 < Xeval X w j) →
      ∀ w ∈ W, ¬ inReg lo hi w
  | .split a b n0 n1, X, lo, hi, h, W, hW, hpos, w, hw, hin => by
    simp only [checkPNode, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨_, _⟩, hsp⟩, h0⟩, h1⟩ := h
    obtain ⟨ha, hb, hab, hloa, hlob⟩ := regSplitOk_spec lo hi a b hsp
    obtain ⟨w', ⟨hw'W, hw'in⟩, hne, hrest⟩ :=
      exists_coord_ne (hW.inter (isOpen_inReg lo hi)) ⟨hw, hin⟩ ⟨a, ha⟩ (w ⟨b, hb⟩)
    have hwb : w' ⟨b, hb⟩ = w ⟨b, hb⟩ := hrest _ (fun e => hab (congrArg Fin.val e).symm)
    rw [← hwb] at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨v, hv, hvin⟩ := split_step lo hi a b ha hb hab hloa w' hw'in hlt
      refine checkPNode_sound order E q n0 (composeX X (splitY a b)) lo (rset hi a qone) h0
        {v | Xeval (splitY a b) v ∈ W} (hW.preimage (continuous_Xeval _)) ?_ v (by simp only [Set.mem_ofPred_eq, hv]; exact hw'W) hvin
      intro v' hv'
      rw [Xeval_composeX]
      exact ⟨(hpos _ hv').1.left, (hpos _ hv').2⟩
    · obtain ⟨v, hv, hvin⟩ := split_step lo hi b a hb ha (Ne.symm hab) hlob w' hw'in hgt
      refine checkPNode_sound order E q n1 (composeX X (splitY b a)) lo (rset hi b qone) h1
        {v | Xeval (splitY b a) v ∈ W} (hW.preimage (continuous_Xeval _)) ?_ v (by simp only [Set.mem_ofPred_eq, hv]; exact hw'W) hvin
      intro v' hv'
      rw [Xeval_composeX]
      exact ⟨(hpos _ hv').1.right, (hpos _ hv').2⟩
  | .cut a c n0 n1, X, lo, hi, h, W, hW, hpos, w, hw, hin => by
    simp only [checkPNode, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨_, _⟩, hcut⟩, h0⟩, h1⟩ := h
    have ha := regCutOk_spec lo hi a c hcut
    obtain ⟨w', ⟨hw'W, hw'in⟩, hne, _⟩ := exists_coord_ne (hW.inter (isOpen_inReg lo hi)) ⟨hw, hin⟩ ⟨a, ha⟩ (valQ c)
    obtain ⟨hc0, hc1⟩ := cut_step lo hi a ha c w' hw'in
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact checkPNode_sound order E q n0 X lo (rset hi a c) h0 W hW
        (fun v hv => ⟨(hpos v hv).1.left, (hpos v hv).2⟩) w' hw'W (hc0 hlt)
    · exact checkPNode_sound order E q n1 X (rset lo a c) hi h1 W hW
        (fun v hv => ⟨(hpos v hv).1.right, (hpos v hv).2⟩) w' hw'W (hc1 hgt)
  | .boxes bs, X, lo, hi, h, W, hW, hpos, w, hw, hin => by
    simp only [checkPNode, Bool.and_eq_true, Array.all_eq_true'] at h
    obtain ⟨⟨⟨_, _⟩, hcov⟩, hboxes⟩ := h
    obtain ⟨bx, hbx, hcl⟩ := coversRegion_sound bs lo hi hcov w (fun j => ⟨(hin j).1.le, (hin j).2.le⟩)
    have hchk := hboxes bx hbx
    have hlh := checkBoxF_box _ bx hchk
    obtain ⟨w', hw'W, hw'in⟩ := exists_mem_open_box hW hw (fun j => valQ (bx.loQ j)) (fun j => valQ (bx.hiQ j))
      (fun j => (hlh j).1) hcl
    obtain ⟨y, hy, hyx⟩ := exists_box_y bx hlh w' hw'in
    obtain ⟨hp, hX⟩ := hpos w' hw'W
    apply checkPBox_sound order E X bx hchk q y hy (by rw [hyx]; exact hX)
    rw [hyx]
    exact hp bx (Array.mem_toList_iff.mpr hbx)
  | .flip b n, X, lo, hi, h, W, hW, hpos, w, hw, hin => by
    simp only [checkPNode, Bool.and_eq_true] at h
    obtain ⟨⟨hreg, _⟩, hn⟩ := h
    obtain ⟨hvin, hvv⟩ := flip_step lo hi b hreg w hin
    refine checkPNode_sound order E q n (composeX X (flipY b)) _ _ hn
      {v | Xeval (flipY b) v ∈ W} (hW.preimage (continuous_Xeval _)) ?_ (Xeval (flipY b) w)
      (by simp only [Set.mem_ofPred_eq, hvv]; exact hw) hvin
    intro v' hv'
    rw [Xeval_composeX]
    exact hpos _ hv'

/-- **A checked tree in a monomial chart.**  The region `[lo, hi]` of the coordinates `w`, gaps `g = w^M`: no open set
of points at which all terms of all leaves of the tree are positive meets the open region. -/
theorem checkMNode_sound (order : List Nat) (q : Nat → ℝ) :
    ∀ (nd : SNode) (M : Array (Array Nat)) (lo hi : Array (Int × Int)), checkMNode order nd M lo hi = true →
    ∀ W : Set (Fin 3 → ℝ), IsOpen W → (∀ w ∈ W, BoxesPos order q nd.leaves (chartU M w)) →
      ∀ w ∈ W, ¬ inReg lo hi w
  | .split a b n0 n1, M, lo, hi, h, W, hW, hpos, w, hw, hin => by
    simp only [checkMNode, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, hsp⟩, h0⟩, h1⟩ := h
    obtain ⟨ha, hb, hab, hloa, hlob⟩ := regSplitOk_spec lo hi a b hsp
    obtain ⟨w', ⟨hw'W, hw'in⟩, hne, hrest⟩ :=
      exists_coord_ne (hW.inter (isOpen_inReg lo hi)) ⟨hw, hin⟩ ⟨a, ha⟩ (w ⟨b, hb⟩)
    have hwb : w' ⟨b, hb⟩ = w ⟨b, hb⟩ := hrest _ (fun e => hab (congrArg Fin.val e).symm)
    rw [← hwb] at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨v, hv, hvin⟩ := split_step lo hi a b ha hb hab hloa w' hw'in hlt
      refine checkMNode_sound order q n0 (splitM M a b) lo (rset hi a qone) h0
        {v | Xeval (splitY a b) v ∈ W} (hW.preimage (continuous_Xeval _)) ?_ v (by simp only [Set.mem_ofPred_eq, hv]; exact hw'W) hvin
      intro v' hv'
      rw [chartU_splitM M a b ha hb hab]
      exact (hpos _ hv').left
    · obtain ⟨v, hv, hvin⟩ := split_step lo hi b a hb ha (Ne.symm hab) hlob w' hw'in hgt
      refine checkMNode_sound order q n1 (splitM M b a) lo (rset hi b qone) h1
        {v | Xeval (splitY b a) v ∈ W} (hW.preimage (continuous_Xeval _)) ?_ v (by simp only [Set.mem_ofPred_eq, hv]; exact hw'W) hvin
      intro v' hv'
      rw [chartU_splitM M b a hb ha (Ne.symm hab)]
      exact (hpos _ hv').right
  | .cut a c n0 n1, M, lo, hi, h, W, hW, hpos, w, hw, hin => by
    simp only [checkMNode, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, hcut⟩, h0⟩, h1⟩ := h
    have ha := regCutOk_spec lo hi a c hcut
    obtain ⟨w', ⟨hw'W, hw'in⟩, hne, _⟩ := exists_coord_ne (hW.inter (isOpen_inReg lo hi)) ⟨hw, hin⟩ ⟨a, ha⟩ (valQ c)
    obtain ⟨hc0, hc1⟩ := cut_step lo hi a ha c w' hw'in
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact checkMNode_sound order q n0 M lo (rset hi a c) h0 W hW (fun v hv => (hpos v hv).left) w' hw'W (hc0 hlt)
    · exact checkMNode_sound order q n1 M (rset lo a c) hi h1 W hW (fun v hv => (hpos v hv).right) w' hw'W (hc1 hgt)
  | .boxes bs, M, lo, hi, h, W, hW, hpos, w, hw, hin => by
    simp only [checkMNode, Bool.and_eq_true, Array.all_eq_true'] at h
    obtain ⟨⟨_, hcov⟩, hboxes⟩ := h
    obtain ⟨bx, hbx, hcl⟩ := coversRegion_sound bs lo hi hcov w (fun j => ⟨(hin j).1.le, (hin j).2.le⟩)
    have hchk := hboxes bx hbx
    have hlh := checkBox_box order M bx hchk
    obtain ⟨w', hw'W, hw'in⟩ := exists_mem_open_box hW hw (fun j => valQ (bx.loQ j)) (fun j => valQ (bx.hiQ j))
      (fun j => (hlh j).1) hcl
    obtain ⟨y, hy, hyx⟩ := exists_box_y bx hlh w' hw'in
    apply checkBox_sound order M bx hchk q y hy
    rw [hyx]
    exact hpos w' hw'W bx (Array.mem_toList_iff.mpr hbx)
  | .flip b n, M, lo, hi, h, W, hW, hpos, w, hw, hin => by
    simp only [checkMNode, Bool.and_eq_true] at h
    obtain ⟨⟨hreg, hfl⟩, hn⟩ := h
    obtain ⟨_, hnn⟩ := regFlipOk_spec lo hi b hfl
    obtain ⟨hvin, hvv⟩ := flip_step lo hi b hreg w hin
    refine checkPNode_sound order M q n (flipY b) _ _ hn
      {v | Xeval (flipY b) v ∈ W ∧ v ∈ {v | inReg lo hi (Xeval (flipY b) v)}}
      ((hW.preimage (continuous_Xeval _)).inter ((isOpen_inReg lo hi).preimage (continuous_Xeval _))) ?_
      (Xeval (flipY b) w) (by simp only [Set.mem_ofPred_eq, hvv]; exact ⟨hw, hin⟩) hvin
    intro v' hv'
    exact ⟨hpos _ hv'.1, fun j => inReg_pos lo hi hreg hnn _ hv'.2 j⟩

end Trees

/-! ### What a checked case proves -/

section SCertificate

/-- the open region of the chart box `sb` (chart with exponent matrix `E`, chamber `order`) holds no point of an open
set at which all terms of all boxes with an identity of `sb` (the box, or the leaves of its tree) are positive
(non-negative for `R`, `S`) -/
def SBoxRefuted (order : List Nat) (E : Array (Array Nat)) (sb : SBox) : Prop :=
  ∀ (q : Nat → ℝ) (W : Set (Fin 3 → ℝ)), IsOpen W → (∀ w ∈ W, BoxesPos order q sb.leaves (chartU E w)) →
    ∀ w ∈ W, ¬ inReg (boxLo sb.box) (boxHi sb.box) w

theorem checkSBox_box (order : List Nat) (E : Array (Array Nat)) (sb : SBox) (h : checkSBox order E sb = true)
    (j : Fin 3) : valQ (sb.box.loQ j) < valQ (sb.box.hiQ j) ∧ (0 : ℝ) < (sb.box.d.getD j 1 : ℝ) := by
  unfold checkSBox at h
  cases ht : sb.tree with
  | none => rw [ht] at h; exact checkBox_box order E sb.box h j
  | some nd =>
    rw [ht] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨_, hb3⟩, hd3⟩, _⟩, hb⟩, hd⟩, _⟩ := h
    exact box_facts sb.box hb3 hd3 hb hd j

theorem checkSBox_sound (order : List Nat) (E : Array (Array Nat)) (sb : SBox) (h : checkSBox order E sb = true) :
    SBoxRefuted order E sb := by
  intro q W hW hpos w hw hin
  have hlh := checkSBox_box order E sb h
  unfold checkSBox at h
  cases ht : sb.tree with
  | none =>
    rw [ht] at h
    obtain ⟨y, hy, hyx⟩ := exists_box_y sb.box hlh w ((inReg_boxLo sb.box w).mp hin)
    apply checkBox_sound order E sb.box h q y hy
    rw [hyx]
    exact hpos w hw sb.box (by simp [SBox.leaves, ht])
  | some nd =>
    rw [ht] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact checkMNode_sound order q nd E _ _ h.2 W hW (fun v hv => by simpa [SBox.leaves, ht] using hpos v hv) w hw hin

/-- a case by charts with trees: (1) every chart has an exponent matrix `E = chartE par` and every chart box is refuted;
(2) for every quadric `q`, an open set `U` of gap vectors `g > 0`, closed under positive scaling, at each of which every
term of every box with an identity (the chart boxes with a plain identity and the leaves of the trees) is positive
(non-negative for `R`, `S`) is empty.  Part (2) is the statement of `BCaseRefuted` for these cases. -/
def SCaseRefuted (cs : SCase) : Prop :=
  (∀ ch ∈ cs.charts, ∃ E, chartE ch.par = some E ∧ ∀ sb ∈ ch.boxes, SBoxRefuted cs.order E sb) ∧
  ∀ (q : Nat → ℝ) (U : Set (Fin 4 → ℝ)), IsOpen U → (∀ g ∈ U, ∀ t, 0 < g t) →
    (∀ g ∈ U, ∀ s : ℝ, 0 < s → (fun t => s * g t) ∈ U) →
    (∀ g ∈ U, ∀ ch ∈ cs.charts, ∀ bx ∈ ch.leaves, ∀ e ∈ bx.entries,
      TermPos (bx.term e) (termR cs.order I4 g q (bx.term e))) → U = ∅

/-- every case with tree certificates (`status = 1`), in every gauge of the file, is refuted -/
def SCertRefuted (c : SCert) : Prop := ∀ p ∈ c.parts, ∀ cs ∈ p.cases, cs.status = 1 → SCaseRefuted cs

/-- **The case-level statement for charts with trees** (the form of `checkBCase_open`): an open, scale-invariant set of
gap vectors at which all terms of all boxes with an identity are positive is empty -/
theorem checkSCase_open (cs : SCase) (h : checkSCase cs = true) (q : Nat → ℝ) (U : Set (Fin 4 → ℝ)) (hU : IsOpen U)
    (hpos : ∀ g ∈ U, ∀ t, 0 < g t) (hscale : ∀ g ∈ U, ∀ s : ℝ, 0 < s → (fun t => s * g t) ∈ U)
    (hterms : ∀ g ∈ U, ∀ ch ∈ cs.charts, ∀ bx ∈ ch.leaves, ∀ e ∈ bx.entries,
      TermPos (bx.term e) (termR cs.order I4 g q (bx.term e))) : U = ∅ := by
  simp only [checkSCase, Bool.and_eq_true, Array.all_eq_true'] at h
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
  -- a closed chart box containing x
  obtain ⟨bx, hbx, hin⟩ := coversCube_sound (ch.boxes.map (·.box)) hcube x hx01
  obtain ⟨sb, hsb, rfl⟩ := Array.mem_map.mp hbx
  have hsbok := hboxes sb hsb
  have hlh := checkSBox_box cs.order E sb hsbok
  -- move x into the open box, staying in the preimage of U
  have hxU : x ∈ (chartU E) ⁻¹' U := by rw [Set.mem_preimage, hphi]; exact hg'U
  obtain ⟨x', hx'U, hx'in⟩ := exists_mem_open_box (hU.preimage (continuous_chartU E)) hxU
    (fun j => valQ (sb.box.loQ j)) (fun j => valQ (sb.box.hiQ j)) (fun j => (hlh j).1) hin
  apply checkSBox_sound cs.order E sb hsbok q ((chartU E) ⁻¹' U) (hU.preimage (continuous_chartU E)) ?_ x' hx'U
    ((inReg_boxLo sb.box x').mpr hx'in)
  intro w hw bx hbx e he
  exact hterms _ hw ch hchm' bx (List.mem_flatMap.mpr ⟨sb, Array.mem_toList_iff.mpr hsb, hbx⟩) e he

theorem checkSCase_sound (cs : SCase) (h : checkSCase cs = true) : SCaseRefuted cs := by
  refine ⟨?_, fun q U hU hpos hscale hterms => checkSCase_open cs h q U hU hpos hscale hterms⟩
  simp only [checkSCase, Bool.and_eq_true, Array.all_eq_true'] at h
  obtain ⟨_, hch⟩ := h
  intro ch hc
  obtain ⟨_, hrest⟩ := hch ch hc
  split at hrest
  · rename_i E hE
    simp only [Bool.and_eq_true, Array.all_eq_true'] at hrest
    exact ⟨E, hE, fun sb hsb => checkSBox_sound cs.order E sb (hrest.2 sb hsb)⟩
  · exact absurd hrest (by simp)

theorem checkSCert_sound (c : SCert) (h : checkSCert c = true) : SCertRefuted c := by
  intro p hp cs hcs hk
  simp only [checkSCert, Array.all_eq_true'] at h
  have := h p hp cs hcs
  simp only [hk, bne_self_eq_false, Bool.false_or] at this
  exact checkSCase_sound cs this

/-- **The theorem used for every certificate with tree data**: the check of the string succeeds, so it encodes tree
data all of whose cases with tree certificates are refuted. -/
theorem checkSStr_sound (s : String) (h : checkSStr s = true) : ∃ c, sparse s = some c ∧ SCertRefuted c := by
  unfold checkSStr at h
  split at h
  · rename_i c hc; exact ⟨c, hc, checkSCert_sound c h⟩
  · exact absurd h (by simp)

/-- one chart box (test format): the string encodes a chart box whose region holds no point of an open set at which
all terms of its leaf boxes are positive -/
theorem checkSTreeStr_sound (s : String) (h : checkSTreeStr s = true) :
    ∃ tr, stparse s = some tr ∧ ∃ E, chartE tr.par = some E ∧ SBoxRefuted tr.order E tr.box := by
  unfold checkSTreeStr at h
  split at h
  · rename_i tr htr
    refine ⟨tr, htr, ?_⟩
    unfold checkSTree at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, hrest⟩ := h
    split at hrest
    · rename_i E hE
      simp only [Bool.and_eq_true] at hrest
      exact ⟨E, hE, checkSBox_sound tr.order E tr.box hrest.2⟩
    · exact absurd hrest (by simp)
  · exact absurd h (by simp)

end SCertificate

end ProdCert
