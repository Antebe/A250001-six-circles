import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import ProdCheck.Check


/-!
# Soundness of the certificate checker (cases by cones)

The real-valued semantics of the terms (`termG`, `termR`: planes, triple points, the quadric, as in
prodverify.py) and the soundness of `ProdCheck/Check.lean`:

* `checkCone_sound`: if `checkCone order c = true`, there are no `q : ℕ → ℝ`, `u : Fin 4 → ℝ` with
  all `u j > 0` at which every term of the certificate of the cone is positive (`≥ 0` for `R`, `S`);
* `checkCase_sound`: a case by cones is refuted (`CaseRefuted`): every cone, and every open set of
  gap vectors at which all terms of all cones are positive is empty;
* `checkStr_sound`: the corollary for the string of a data module.
-/

set_option linter.style.longLine false

namespace ProdCert

open UPoly

section Eval

variable {R : Type*} [CommRing R]

/-! ### Evaluation of polynomials -/

/-- value of a monomial -/
def UMono.eval (u : Fin 4 → R) (m : UMono) : R := u 0 ^ m.e0 * u 1 ^ m.e1 * u 2 ^ m.e2 * u 3 ^ m.e3

@[simp] theorem UMono.eval_mul (u : Fin 4 → R) (a b : UMono) : (a.mul b).eval u = a.eval u * b.eval u := by
  simp only [UMono.eval, UMono.mul, pow_add]; ring

@[simp] theorem UMono.eval_one (u : Fin 4 → R) : UMono.one.eval u = 1 := by simp [UMono.eval, UMono.one]

/-- value of a polynomial -/
def UPoly.eval (u : Fin 4 → R) (p : List (UMono × Int)) : R := (p.map fun a => (a.2 : R) * a.1.eval u).sum

@[simp] theorem UPoly.eval_nil (u : Fin 4 → R) : UPoly.eval u [] = 0 := rfl

@[simp] theorem UPoly.eval_cons (u : Fin 4 → R) (a : UMono × Int) (p : List (UMono × Int)) :
    UPoly.eval u (a :: p) = (a.2 : R) * a.1.eval u + UPoly.eval u p := by
  simp [UPoly.eval]

@[simp] theorem UPoly.eval_append (u : Fin 4 → R) (p p' : List (UMono × Int)) :
    UPoly.eval u (p ++ p') = UPoly.eval u p + UPoly.eval u p' := by
  simp [UPoly.eval]

theorem UPoly.eval_perm (u : Fin 4 → R) {p p' : List (UMono × Int)} (h : p.Perm p') :
    UPoly.eval u p = UPoly.eval u p' :=
  (h.map _).sum_eq

theorem UPoly.eval_mergeAdj (u : Fin 4 → R) (p : List (UMono × Int)) :
    UPoly.eval u (mergeAdj p) = UPoly.eval u p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    rw [mergeAdj, eval_cons, ← ih]
    generalize mergeAdj rest = l
    rcases l with _ | ⟨b, l⟩
    · by_cases h : a.2 = 0 <;> simp [h]
    · simp only
      split_ifs with h1 h2 h3
      · have h2' : (a.2 : R) + (b.2 : R) = 0 := by rw [← Int.cast_add, h2, Int.cast_zero]
        simp only [eval_cons, h1]
        linear_combination (-(UMono.eval u b.1)) * h2'
      · simp only [eval_cons, h1]; push_cast; ring
      · simp [h3]
      · simp

@[simp] theorem UPoly.eval_norm (u : Fin 4 → R) (p : UPoly) : UPoly.eval u (norm p) = UPoly.eval u p := by
  rw [norm, eval_mergeAdj]
  exact eval_perm u (List.mergeSort_perm _ _)

@[simp] theorem UPoly.eval_const (u : Fin 4 → R) (c : Int) : UPoly.eval u (const c) = (c : R) := by
  by_cases h : c = 0 <;> simp [const, h]

@[simp] theorem UPoly.eval_add (u : Fin 4 → R) (p p' : UPoly) : UPoly.eval u (add p p') = UPoly.eval u p + UPoly.eval u p' := by
  simp [add]

@[simp] theorem UPoly.eval_neg (u : Fin 4 → R) (p : UPoly) : UPoly.eval u (neg p) = -UPoly.eval u p := by
  induction p with
  | nil => simp [neg]
  | cons a p ih => simp only [neg, List.map_cons, eval_cons] at *; rw [ih]; push_cast; ring

@[simp] theorem UPoly.eval_sub (u : Fin 4 → R) (p p' : UPoly) : UPoly.eval u (sub p p') = UPoly.eval u p - UPoly.eval u p' := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem UPoly.eval_smul (u : Fin 4 → R) (k : Int) (p : UPoly) : UPoly.eval u (smul k p) = (k : R) * UPoly.eval u p := by
  induction p with
  | nil => simp [smul]
  | cons a p ih => simp only [smul, List.map_cons, eval_cons] at *; rw [ih]; push_cast; ring

theorem UPoly.eval_map_mul (u : Fin 4 → R) (a : UMono × Int) (p : UPoly) :
    UPoly.eval u (p.map fun b => (a.1.mul b.1, a.2 * b.2)) = (a.2 : R) * a.1.eval u * UPoly.eval u p := by
  induction p with
  | nil => simp
  | cons b p ih => simp only [List.map_cons, eval_cons, UMono.eval_mul] at *; rw [ih]; push_cast; ring

@[simp] theorem UPoly.eval_mulRaw (u : Fin 4 → R) (p p' : UPoly) : UPoly.eval u (mulRaw p p') = UPoly.eval u p * UPoly.eval u p' := by
  induction p with
  | nil => simp [mulRaw]
  | cons a p ih =>
    simp only [mulRaw, List.flatMap_cons, eval_append, eval_map_mul, eval_cons] at *
    rw [ih]; ring

@[simp] theorem UPoly.eval_mul (u : Fin 4 → R) (p p' : UPoly) : UPoly.eval u (mul p p') = UPoly.eval u p * UPoly.eval u p' := by
  simp [mul]

@[simp] theorem UPoly.eval_sum (u : Fin 4 → R) (l : List UPoly) : UPoly.eval u (UPoly.sum l) = (l.map (UPoly.eval u)).sum := by
  rw [UPoly.sum, eval_norm]
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

@[simp] theorem mul3_eval (u : Fin 4 → R) (a b c : UPoly) : UPoly.eval u (mul3 a b c) = UPoly.eval u a * UPoly.eval u b * UPoly.eval u c := by
  simp [mul3]

end Eval

/-! ### The real-valued semantics of the terms -/

section Semantics

variable {R : Type*} [CommRing R]

/-- gap `t` of the chamber on the cone `g = M u`: `g_t = Σ_j M[t][j] u_j` (`M` row-major) -/
def gapR (M : Array Int) (u : Fin 4 → R) (t : Nat) : R :=
  (M.getD (4 * t) 0 : R) * u 0 + (M.getD (4 * t + 1) 0 : R) * u 1 + (M.getD (4 * t + 2) 0 : R) * u 2 +
    (M.getD (4 * t + 3) 0 : R) * u 3

/-- coordinate `c` of plane `t` when the gaps of the chamber `order` are `g`: planes `0..3` are the coordinate planes,
plane `4` is `(1,1,1,1)`, plane `5` (and above) is `H5`, whose coordinate `c` is the value of the symbol `c + 1` minus the
value of the symbol `0`, the signed sum of the gaps between them -/
def planeG (order : List Nat) (g : Nat → R) (t c : Nat) : R :=
  if t < 4 then (if c = t then 1 else 0)
  else if t = 4 then 1
  else (h5Sign order c : R) * ((h5Gaps order c).map g).sum

/-- determinant of a 3 × 3 matrix -/
def det3R (m : Nat → Nat → R) : R :=
  m 0 0 * m 1 1 * m 2 2 + m 0 1 * m 1 2 * m 2 0 + m 0 2 * m 1 0 * m 2 1 -
    m 0 0 * m 1 2 * m 2 1 - m 0 1 * m 1 0 * m 2 2 - m 0 2 * m 1 1 * m 2 0

/-- coordinate `l` of the cofactor vector of three rows `P 0, P 1, P 2` (`(-1)^l` times the minor without column `l`):
the point common to the three planes -/
def cofR (P : Nat → Nat → R) (l : Nat) : R :=
  if l % 2 = 0 then det3R (fun r k => P r (colSkip l k)) else -det3R (fun r k => P r (colSkip l k))

/-- the triple point `X_t` of three planes, when the gaps are `g` -/
def XG (order : List Nat) (g : Nat → R) (t : Tri) : Fin 4 → R :=
  fun l => cofR (fun r c => planeG order g (t.get r) c) l

/-- the bilinear form of the quadric with coefficients `q 0 .. q 9` = `q₀₀ q₀₁ q₀₂ q₀₃ q₁₁ q₁₂ q₁₃ q₂₂ q₂₃ q₃₃` (`PAIRS`) -/
def QR (q : Nat → R) (x y : Fin 4 → R) : R :=
  q 0 * (x 0 * y 0) + q 1 * (x 0 * y 1 + x 1 * y 0) + q 2 * (x 0 * y 2 + x 2 * y 0) + q 3 * (x 0 * y 3 + x 3 * y 0) +
  q 4 * (x 1 * y 1) + q 5 * (x 1 * y 2 + x 2 * y 1) + q 6 * (x 1 * y 3 + x 3 * y 1) +
  q 7 * (x 2 * y 2) + q 8 * (x 2 * y 3 + x 3 * y 2) + q 9 * (x 3 * y 3)

/-- the value of a term at the quadric `q` when the gaps of the chamber are `g` (prodverify.py, `Terms.get`) -/
def termG (order : List Nat) (g : Nat → R) (q : Nat → R) : Term → R
  | .L s1 a1 b1 s2 a2 b2 =>
    ((s1 : R) * QR q (XG order g a1) (XG order g b1)) * ((s2 : R) * QR q (XG order g a2) (XG order g b2))
  | .D P S => QR q (XG order g P) (XG order g S) ^ 2 - QR q (XG order g P) (XG order g P) * QR q (XG order g S) (XG order g S)
  | .N P S => QR q (XG order g P) (XG order g P) * QR q (XG order g S) (XG order g S) - QR q (XG order g P) (XG order g S) ^ 2
  | .A w X cx P cp S cr =>
    if w = 1 then
      ((cx * cp : Int) : R) * (QR q (XG order g P) (XG order g S) * QR q (XG order g X) (XG order g S) -
        QR q (XG order g S) (XG order g S) * QR q (XG order g X) (XG order g P))
    else
      ((cx * cr : Int) : R) * (QR q (XG order g P) (XG order g S) * QR q (XG order g X) (XG order g P) -
        QR q (XG order g P) (XG order g P) * QR q (XG order g X) (XG order g S))
  | .R X z => QR q (XG order g X) (fun i => (z.getD i 0 : R)) ^ 2 -
      QR q (XG order g X) (XG order g X) * QR q (fun i => (z.getD i 0 : R)) (fun i => (z.getD i 0 : R))
  | .S z => (((List.range 10).map fun i => (z.getD i 0 : R) * q i).sum) ^ 2

/-- the value of a term on the cone `g = M u` -/
def termR (order : List Nat) (M : Array Int) (u : Fin 4 → R) (q : Nat → R) (t : Term) : R := termG order (gapR M u) q t

/-! ### The polynomials of the checker evaluate to the semantics -/

theorem sum_map_sub' {α : Type*} (l : List α) (f g : α → R) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem sum_map_mul_left' {α : Type*} (l : List α) (k : R) (f : α → R) :
    (l.map fun x => k * f x).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

/-- value of entry `i` of a vector of polynomials -/
def evalV (u : Fin 4 → R) (A : Array UPoly) (i : Nat) : R := UPoly.eval u (A.getD i [])

theorem getD_ofFn {α : Type*} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) (h : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD, h]

theorem eval_gapP (M : Array Int) (u : Fin 4 → R) (t : Nat) : UPoly.eval u (gapP M t) = gapR M u t := by
  rw [gapP, eval_norm, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp [UMono.var, UMono.eval, gapR]; ring

theorem eval_planeP (order : List Nat) (M : Array Int) (u : Fin 4 → R) (t c : Nat) :
    UPoly.eval u (planeP order M t c) = planeG order (gapR M u) t c := by
  unfold planeP planeG
  split_ifs <;> simp [List.map_map, Function.comp_def, eval_gapP]

theorem eval_det3P (u : Fin 4 → R) (m : Nat → Nat → UPoly) :
    UPoly.eval u (det3P m) = det3R (fun r k => UPoly.eval u (m r k)) := by
  simp [det3P, det3R]; ring

theorem eval_cofP (u : Fin 4 → R) (P : Nat → Nat → UPoly) (l : Nat) :
    UPoly.eval u (cofP P l) = cofR (fun r c => UPoly.eval u (P r c)) l := by
  unfold cofP cofR
  split_ifs <;> simp [eval_det3P]

theorem evalV_XP (order : List Nat) (M : Array Int) (u : Fin 4 → R) (t : Tri) (l : Nat) (hl : l < 4) :
    evalV u (XP order M t) l = XG order (gapR M u) t ⟨l, hl⟩ := by
  simp only [evalV, XP, getD_ofFn _ _ _ hl, eval_cofP, XG, eval_planeP]

theorem xCache_eq (order : List Nat) (M : Array Int) (t : Tri) : xCache order M t = XP order M t := by
  obtain ⟨a, b, c⟩ := t
  unfold xCache
  dsimp only
  split_ifs with h
  · obtain ⟨ha, hb, hc⟩ := h
    rw [getD_ofFn _ _ _ (by omega)]
    change XP order M _ = XP order M _
    congr 1
    simp only [Tri.mk.injEq]
    omega
  · rfl

theorem evalV_xCache (order : List Nat) (M : Array Int) (u : Fin 4 → R) (t : Tri) :
    (fun l : Fin 4 => evalV u (xCache order M t) l) = XG order (gapR M u) t := by
  funext l
  rw [xCache_eq, evalV_XP order M u t l l.isLt]

/-- coefficient `n` of `Q(x, y)` as a linear form in `q` -/
def qcoef (x y : Nat → R) (n : Nat) : R :=
  if pairA n = pairB n then x (pairA n) * y (pairA n) else x (pairA n) * y (pairB n) + x (pairB n) * y (pairA n)

theorem evalV_qrowP (u : Fin 4 → R) (x y : Array UPoly) (n : Nat) (hn : n < 10) :
    evalV u (qrowP x y) n = qcoef (evalV u x) (evalV u y) n := by
  unfold evalV qrowP qcoef
  rw [getD_ofFn _ _ _ hn]
  split_ifs <;> simp

/-- the linear form `Σ q_i A_i` (`A` a vector of 10 polynomials) -/
def lin (q : Nat → R) (u : Fin 4 → R) (A : Array UPoly) : R := ((List.range 10).map fun i => q i * evalV u A i).sum

theorem pairs_eq : (List.range 10).map (fun n => (pairA n, pairB n)) =
    [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)] := by decide

theorem lin_qrowP (q : Nat → R) (u : Fin 4 → R) (x y : Array UPoly) :
    lin q u (qrowP x y) = QR q (fun i : Fin 4 => evalV u x i) (fun i : Fin 4 => evalV u y i) := by
  have e : ((List.range 10).map fun i => q i * evalV u (qrowP x y) i) =
      ((List.range 10).map fun i => q i * qcoef (evalV u x) (evalV u y) i) := by
    apply List.map_congr_left
    intro n hn
    rw [evalV_qrowP u x y n (List.mem_range.mp hn)]
  have e2 : ((List.range 10).map fun i => q i * qcoef (evalV u x) (evalV u y) i) =
      ((List.range 10).map (fun n => (pairA n, pairB n))).map (fun ab => q (if ab.1 = 0 ∧ ab.2 = 0 then 0 else
        if ab.1 = 0 ∧ ab.2 = 1 then 1 else if ab.1 = 0 ∧ ab.2 = 2 then 2 else if ab.1 = 0 ∧ ab.2 = 3 then 3 else
        if ab.1 = 1 ∧ ab.2 = 1 then 4 else if ab.1 = 1 ∧ ab.2 = 2 then 5 else if ab.1 = 1 ∧ ab.2 = 3 then 6 else
        if ab.1 = 2 ∧ ab.2 = 2 then 7 else if ab.1 = 2 ∧ ab.2 = 3 then 8 else 9) *
        (if ab.1 = ab.2 then evalV u x ab.1 * evalV u y ab.1 else evalV u x ab.1 * evalV u y ab.2 + evalV u x ab.2 * evalV u y ab.1)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro n hn
    have hn' := List.mem_range.mp hn
    interval_cases n <;> rfl
  rw [lin, e, e2, pairs_eq]
  simp [QR]
  ring

/-- coefficient `n` of the product of two linear forms in `q` (monomial `q_i q_j`, `QQ`) -/
def fcoef (a b : Nat → R) (n : Nat) : R :=
  if qqA n = qqB n then a (qqA n) * b (qqA n) else a (qqA n) * b (qqB n) + a (qqB n) * b (qqA n)

theorem evalV_formP (u : Fin 4 → R) (A B : Array UPoly) (n : Nat) (hn : n < 55) :
    evalV u (formP A B) n = fcoef (evalV u A) (evalV u B) n := by
  unfold evalV formP fcoef
  rw [getD_ofFn _ _ _ hn]
  split_ifs <;> simp

/-- the quadratic form `Σ_n q_i q_j F_n` (`F` a vector of 55 polynomials, monomials `QQ`) -/
def qeval (q : Nat → R) (u : Fin 4 → R) (F : Array UPoly) : R :=
  ((List.range 55).map fun n => q (qqA n) * q (qqB n) * evalV u F n).sum

theorem qq_eq : (List.range 55).map (fun n => (qqA n, qqB n)) =
    [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),
     (2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,4),(4,5),(4,6),(4,7),
     (4,8),(4,9),(5,5),(5,6),(5,7),(5,8),(5,9),(6,6),(6,7),(6,8),(6,9),(7,7),(7,8),(7,9),(8,8),(8,9),(9,9)] := by decide

/-- the 55 coefficients of a product of two linear forms -/
theorem form_identity (q a b : Nat → R) :
    ((List.range 55).map fun n => q (qqA n) * q (qqB n) * fcoef a b n).sum =
      ((List.range 10).map fun i => q i * a i).sum * ((List.range 10).map fun j => q j * b j).sum := by
  have e : ((List.range 55).map fun n => q (qqA n) * q (qqB n) * fcoef a b n) =
      ((List.range 55).map (fun n => (qqA n, qqB n))).map (fun ij => q ij.1 * q ij.2 *
      (if ij.1 = ij.2 then a ij.1 * b ij.1 else a ij.1 * b ij.2 + a ij.2 * b ij.1)) := by
    rw [List.map_map]; rfl
  rw [e, qq_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.range_succ, List.range_zero]
  norm_num
  ring

theorem qeval_formP (q : Nat → R) (u : Fin 4 → R) (A B : Array UPoly) :
    qeval q u (formP A B) = lin q u A * lin q u B := by
  have e : ((List.range 55).map fun n => q (qqA n) * q (qqB n) * evalV u (formP A B) n) =
      ((List.range 55).map fun n => q (qqA n) * q (qqB n) * fcoef (evalV u A) (evalV u B) n) := by
    apply List.map_congr_left
    intro n hn
    rw [evalV_formP u A B n (List.mem_range.mp hn)]
  rw [qeval, e, form_identity]
  rfl

theorem evalV_vsub (u : Fin 4 → R) (A B : Array UPoly) (n : Nat) (hn : n < 55) :
    evalV u (vsub A B) n = evalV u A n - evalV u B n := by
  simp [evalV, vsub, getD_ofFn _ _ _ hn]

theorem qeval_vsub (q : Nat → R) (u : Fin 4 → R) (A B : Array UPoly) :
    qeval q u (vsub A B) = qeval q u A - qeval q u B := by
  have e : ((List.range 55).map fun n => q (qqA n) * q (qqB n) * evalV u (vsub A B) n) =
      ((List.range 55).map fun n => q (qqA n) * q (qqB n) * evalV u A n - q (qqA n) * q (qqB n) * evalV u B n) := by
    apply List.map_congr_left
    intro n hn
    rw [evalV_vsub u A B n (List.mem_range.mp hn)]; ring
  rw [qeval, e, sum_map_sub']
  rfl

theorem evalV_vsmul (u : Fin 4 → R) (k : Int) (A : Array UPoly) (n : Nat) :
    evalV u (vsmul k A) n = (k : R) * evalV u A n := by
  unfold evalV vsmul
  by_cases h : n < A.size
  · simp [Array.getD, h]
  · simp [Array.getD, h]

theorem qeval_vsmul (q : Nat → R) (u : Fin 4 → R) (k : Int) (A : Array UPoly) :
    qeval q u (vsmul k A) = (k : R) * qeval q u A := by
  simp only [qeval, evalV_vsmul]
  rw [← sum_map_mul_left']
  congr 1
  apply List.map_congr_left
  intro n _; ring

theorem lin_vsmul (q : Nat → R) (u : Fin 4 → R) (k : Int) (A : Array UPoly) :
    lin q u (vsmul k A) = (k : R) * lin q u A := by
  simp only [lin, evalV_vsmul]
  rw [← sum_map_mul_left']
  congr 1
  apply List.map_congr_left
  intro n _; ring

theorem evalV_constVec (u : Fin 4 → R) (n : Nat) (z : Array Int) (i : Nat) (hi : i < n) :
    evalV u (constVec n z) i = (z.getD i 0 : R) := by
  simp [evalV, constVec, getD_ofFn _ _ _ hi]

theorem evalV_constVec4 (u : Fin 4 → R) (z : Array Int) :
    (fun i : Fin 4 => evalV u (constVec 4 z) i) = fun i : Fin 4 => (z.getD i 0 : R) := by
  funext i; exact evalV_constVec u 4 z i i.isLt

theorem lin_constVec10 (q : Nat → R) (u : Fin 4 → R) (z : Array Int) :
    lin q u (constVec 10 z) = ((List.range 10).map fun i => (z.getD i 0 : R) * q i).sum := by
  unfold lin
  congr 1
  apply List.map_congr_left
  intro n hn
  rw [evalV_constVec u 10 z n (List.mem_range.mp hn)]; ring

/-- the term polynomials of the checker evaluate to the terms -/
theorem qeval_termP (order : List Nat) (M : Array Int) (q : Nat → R) (u : Fin 4 → R) (t : Term) :
    qeval q u (termP (xCache order M) t) = termR order M u q t := by
  cases t with
  | L s1 a1 b1 s2 a2 b2 =>
    simp only [termP, termR, termG, qeval_formP, lin_vsmul, lin_qrowP, evalV_xCache]
  | D P S =>
    simp only [termP, dP, termR, termG, qeval_vsub, qeval_formP, lin_qrowP, evalV_xCache]; ring
  | N P S =>
    simp only [termP, dP, termR, termG, qeval_vsmul, qeval_vsub, qeval_formP, lin_qrowP, evalV_xCache]; push_cast; ring
  | A w X cx P cp S cr =>
    simp only [termP, termR, termG]
    split_ifs <;> simp only [qeval_vsmul, qeval_vsub, qeval_formP, lin_qrowP, evalV_xCache]
  | R X z =>
    simp only [termP, termR, termG, qeval_vsub, qeval_formP, lin_qrowP, evalV_xCache, evalV_constVec4]; ring
  | S z =>
    simp only [termP, termR, termG, qeval_formP, lin_constVec10]; ring

end Semantics

/-! ### The dense expansion of the identity -/

section Dense

variable {R : Type*} [CommRing R]

/-- the monomial `q_i q_j u^e` at position `p` of the dense array (radix `r`) -/
def idxMono (q : Nat → R) (u : Fin 4 → R) (r p : Nat) : R :=
  q (qqA (p % 55)) * q (qqB (p % 55)) *
    UMono.eval u ⟨p / 55 % r, p / 55 / r % r, p / 55 / r / r % r, p / 55 / r / r / r⟩

theorem digit (a b r : Nat) (ha : a < r) : (a + r * b) % r = a ∧ (a + r * b) / r = b := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem idxMono_idx (q : Nat → R) (u : Fin 4 → R) (r n : Nat) (m : UMono) (hn : n < 55) (h0 : m.e0 < r)
    (h1 : m.e1 < r) (h2 : m.e2 < r) :
    idxMono q u r (idx r n m) = q (qqA n) * q (qqB n) * m.eval u := by
  obtain ⟨d1, d2⟩ := digit n (m.e0 + r * (m.e1 + r * (m.e2 + r * m.e3))) 55 hn
  obtain ⟨d3, d4⟩ := digit m.e0 (m.e1 + r * (m.e2 + r * m.e3)) r h0
  obtain ⟨d5, d6⟩ := digit m.e1 (m.e2 + r * m.e3) r h1
  obtain ⟨d7, d8⟩ := digit m.e2 m.e3 r h2
  simp only [idxMono, idx, d1, d2, d3, d4, d5, d6, d7, d8]

theorem lt_mul_of_digit (a b r s : Nat) (ha : a < r) (hb : b < s) : a + r * b < r * s := by
  have : r * b + r ≤ r * s := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
  omega

theorem idx_lt (r n : Nat) (m : UMono) (hn : n < 55) (h : m.lt r = true) : idx r n m < 55 * r ^ 4 := by
  simp only [UMono.lt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have a2 := lt_mul_of_digit _ _ _ _ h2 h3
  have a1 := lt_mul_of_digit _ _ _ _ h1 a2
  have a0 := lt_mul_of_digit _ _ _ _ h0 a1
  have := lt_mul_of_digit _ _ _ _ hn a0
  unfold idx
  calc _ < 55 * (r * (r * (r * r))) := this
    _ = 55 * r ^ 4 := by ring

/-- `Σ_p A[p] · (monomial of p)`: the polynomial represented by the dense array -/
def denseSum (q : Nat → R) (u : Fin 4 → R) (r : Nat) (A : Array Int) : R :=
  ∑ p ∈ Finset.range A.size, (A.getD p 0 : R) * idxMono q u r p

theorem getD_modify (A : Array Int) (k p : Nat) (f : Int → Int) (hk : k < A.size) :
    (A.modify k f).getD p 0 = if p = k then f (A.getD k 0) else A.getD p 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hpk : p = k
  · subst hpk; simp [Array.getElem?_eq_getElem hk]
  · simp [Ne.symm hpk, hpk]

theorem denseSum_modify (q : Nat → R) (u : Fin 4 → R) (r : Nat) (A : Array Int) (k : Nat) (v : Int)
    (hk : k < A.size) :
    denseSum q u r (A.modify k (· + v)) = denseSum q u r A + (v : R) * idxMono q u r k := by
  unfold denseSum
  rw [Array.size_modify]
  have e : ∀ p ∈ Finset.range A.size, ((A.modify k (· + v)).getD p 0 : R) * idxMono q u r p =
      (A.getD p 0 : R) * idxMono q u r p + (if p = k then (v : R) * idxMono q u r p else 0) := by
    intro p _
    rw [getD_modify A k p _ hk]
    by_cases h : p = k
    · subst h; simp; ring
    · simp [h]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
    Finset.sum_ite_eq_of_mem' (Finset.range A.size) k _ (Finset.mem_range.mpr hk)]

theorem size_accum (r : Nat) (w : Int) (mu : UMono) (l : List (Nat × UMono × Int)) (A : Array Int) :
    (accum r w mu A l).size = A.size := by
  induction l generalizing A with
  | nil => rfl
  | cons x l ih => exact (ih _).trans (Array.size_modify)

theorem denseSum_accum (q : Nat → R) (u : Fin 4 → R) (r : Nat) (w : Int) (mu : UMono) :
    ∀ (l : List (Nat × UMono × Int)) (A : Array Int), (∀ x ∈ l, idx r x.1 (x.2.1.mul mu) < A.size) →
      denseSum q u r (accum r w mu A l) =
        denseSum q u r A + (w : R) * (l.map fun x => (x.2.2 : R) * idxMono q u r (idx r x.1 (x.2.1.mul mu))).sum
  | [], A, _ => by simp [accum]
  | x :: l, A, h => by
    have h1 : idx r x.1 (x.2.1.mul mu) < A.size := h x (List.mem_cons_self ..)
    have ih := denseSum_accum q u r w mu l (A.modify (idx r x.1 (x.2.1.mul mu)) (· + w * x.2.2))
      (fun y hy => by rw [Array.size_modify]; exact h y (List.mem_cons_of_mem _ hy))
    change denseSum q u r (accum r w mu (A.modify (idx r x.1 (x.2.1.mul mu)) (· + w * x.2.2)) l) = _
    rw [ih, denseSum_modify q u r A _ _ h1]
    simp only [List.map_cons, List.sum_cons]
    push_cast; ring

theorem denseSum_replicate_zero (q : Nat → R) (u : Fin 4 → R) (r n : Nat) :
    denseSum q u r (Array.replicate n (0 : Int)) = 0 := by
  unfold denseSum
  apply Finset.sum_eq_zero
  intro p hp
  simp [Array.getD]

theorem denseSum_eq_zero (q : Nat → R) (u : Fin 4 → R) (r : Nat) (A : Array Int)
    (h : A.all (· == 0) = true) : denseSum q u r A = 0 := by
  unfold denseSum
  apply Finset.sum_eq_zero
  intro p hp
  rw [Array.all_eq_true] at h
  have hp' := Finset.mem_range.mp hp
  have := h p hp'
  simp only [beq_iff_eq] at this
  simp [Array.getD, hp', this]

/-! ### Flat term polynomials -/

theorem sum_map_flat_aux (q : Nat → R) (u : Fin 4 → R) (mu : UMono) (n : Nat) (p : UPoly) :
    ((p.map fun a => (n, a.1, a.2)).map fun x => (x.2.2 : R) * (q (qqA x.1) * q (qqB x.1) * (x.2.1.mul mu).eval u)).sum
      = mu.eval u * (q (qqA n) * q (qqB n) * UPoly.eval u p) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih]
    simp only [eval_cons, UMono.eval_mul]; ring

theorem sum_map_flat (q : Nat → R) (u : Fin 4 → R) (mu : UMono) (F : Array UPoly) :
    ((flat F).map fun x => (x.2.2 : R) * (q (qqA x.1) * q (qqB x.1) * (x.2.1.mul mu).eval u)).sum
      = mu.eval u * qeval q u F := by
  unfold flat qeval
  generalize List.range 55 = L
  induction L with
  | nil => simp
  | cons n L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, sum_map_flat_aux, List.map_cons,
      List.sum_cons, evalV]
    ring

theorem fst_lt_of_mem_flat (F : Array UPoly) (x : Nat × UMono × Int) (hx : x ∈ flat F) : x.1 < 55 := by
  unfold flat at hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
  obtain ⟨n, hn, a, _, rfl⟩ := hx
  exact hn

theorem le_flatMax_aux (l : List (Nat × UMono × Int)) (m0 : UMono) :
    (m0.e0 ≤ (l.foldl (fun m x => m.max x.2.1) m0).e0 ∧ m0.e1 ≤ (l.foldl (fun m x => m.max x.2.1) m0).e1 ∧
      m0.e2 ≤ (l.foldl (fun m x => m.max x.2.1) m0).e2 ∧ m0.e3 ≤ (l.foldl (fun m x => m.max x.2.1) m0).e3) ∧
    ∀ x ∈ l, x.2.1.e0 ≤ (l.foldl (fun m x => m.max x.2.1) m0).e0 ∧ x.2.1.e1 ≤ (l.foldl (fun m x => m.max x.2.1) m0).e1 ∧
      x.2.1.e2 ≤ (l.foldl (fun m x => m.max x.2.1) m0).e2 ∧ x.2.1.e3 ≤ (l.foldl (fun m x => m.max x.2.1) m0).e3 := by
  induction l generalizing m0 with
  | nil => simp
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (m0.max y.2.1)
    simp only [List.foldl_cons, UMono.max] at h1 h2 ⊢
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact le_trans (Nat.le_max_left _ _) h1.1
    · exact le_trans (Nat.le_max_left _ _) h1.2.1
    · exact le_trans (Nat.le_max_left _ _) h1.2.2.1
    · exact le_trans (Nat.le_max_left _ _) h1.2.2.2
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨le_trans (Nat.le_max_right _ _) h1.1, le_trans (Nat.le_max_right _ _) h1.2.1,
          le_trans (Nat.le_max_right _ _) h1.2.2.1, le_trans (Nat.le_max_right _ _) h1.2.2.2⟩
      · exact h2 x hx

theorem le_flatMax (l : List (Nat × UMono × Int)) (x : Nat × UMono × Int) (hx : x ∈ l) :
    x.2.1.e0 ≤ (flatMax l).e0 ∧ x.2.1.e1 ≤ (flatMax l).e1 ∧ x.2.1.e2 ≤ (flatMax l).e2 ∧ x.2.1.e3 ≤ (flatMax l).e3 :=
  (le_flatMax_aux l UMono.one).2 x hx

theorem lt_of_le_flatMax (l : List (Nat × UMono × Int)) (x : Nat × UMono × Int) (hx : x ∈ l) (mu : UMono) (r : Nat)
    (h : ((flatMax l).mul mu).lt r = true) : (x.2.1.mul mu).lt r = true := by
  obtain ⟨l0, l1, l2, l3⟩ := le_flatMax l x hx
  simp only [UMono.lt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  simp only [UMono.mul] at h ⊢
  omega

end Dense

/-! ### Soundness -/

section Soundness

/-- `v` is a value the term `t` takes at a realization: positive, or non-negative for the terms `R`, `S` -/
def TermPos (t : Term) (v : ℝ) : Prop := if t.strict = true then 0 < v else 0 ≤ v

theorem getD_map {α β : Type*} (A : Array α) (f : α → β) (i : Nat) (d : β) (d' : α) (h : i < A.size) :
    (A.map f).getD i d = f (A.getD i d') := by
  simp [Array.getD, h]

theorem sum_pos_of_exists {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ x ∈ l, 0 ≤ f x) (h' : ∃ x ∈ l, 0 < f x) :
    0 < (l.map f).sum := by
  induction l with
  | nil => obtain ⟨x, hx, _⟩ := h'; simp at hx
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨x, hx, hpos⟩ := h'
    rcases List.mem_cons.mp hx with rfl | hx
    · have : 0 ≤ (l.map f).sum := List.sum_nonneg (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact h z (List.mem_cons_of_mem _ hz))
      linarith
    · have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) ⟨x, hx, hpos⟩
      linarith [h a (List.mem_cons_self ..)]

theorem UMono.eval_pos (u : Fin 4 → ℝ) (hu : ∀ j, 0 < u j) (m : UMono) : 0 < m.eval u := by
  unfold UMono.eval
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  positivity

theorem denseSum_foldl {R : Type*} [CommRing R] (q : Nat → R) (u : Fin 4 → R) (r : Nat)
    (F : Array (List (Nat × UMono × Int))) (L : Int) :
    ∀ (es : List Entry) (A : Array Int), (∀ e ∈ es, ∀ x ∈ F.getD e.ti [], idx r x.1 (x.2.1.mul e.mu) < A.size) →
      denseSum q u r (es.foldl (fun A e => accum r (weight L e) e.mu A (F.getD e.ti [])) A) =
        denseSum q u r A + (es.map fun e => (weight L e : R) *
          ((F.getD e.ti []).map fun x => (x.2.2 : R) * idxMono q u r (idx r x.1 (x.2.1.mul e.mu))).sum).sum
  | [], A, _ => by simp
  | e :: es, A, hb => by
    rw [List.foldl_cons, denseSum_foldl q u r F L es _ (fun e' he' x hx => by
        rw [size_accum]; exact hb e' (List.mem_cons_of_mem _ he') x hx),
      denseSum_accum q u r _ _ _ _ (hb e (List.mem_cons_self ..))]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- **Soundness of the cone check.**  If `checkCone order c = true`, there is no quadric `q` and no `u` with all
`u j > 0` at which every term of the certificate of the cone `g = M u` (chamber `order`) is positive (non-negative for the
terms `R`, `S`). -/
theorem checkCone_sound (order : List Nat) (c : Cone) (h : checkCone order c = true)
    (q : Nat → ℝ) (u : Fin 4 → ℝ) (hu : ∀ j, 0 < u j) :
    ¬ ∀ e ∈ c.entries, TermPos (c.term e) (termR order c.M u q (c.term e)) := by
  intro hall
  unfold checkCone at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, hok⟩, hstrict⟩, hzero⟩ := h
  rw [Array.all_eq_true'] at hok
  rw [Array.any_eq_true'] at hstrict
  generalize hF : coneFlat order c = F at hok hzero
  generalize coneRadix (F.map flatMax) c = r at hok hzero
  generalize ((c.lcmDen : Nat) : Int) = L at hok hzero
  have hFsize : F.size = c.terms.size := by rw [← hF]; simp [coneFlat]
  -- the facts checked for every entry
  have hent : ∀ e ∈ c.entries.toList, F.getD e.ti [] = flat (termP (xCache order c.M) (c.term e)) ∧
      0 < weight L e ∧ ∀ x ∈ F.getD e.ti [], x.1 < 55 ∧ (x.2.1.mul e.mu).lt r = true := by
    intro e he
    have h1 := hok e (Array.mem_def.mpr he)
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hti, hw⟩, hlt⟩ := h1
    have hFe : F.getD e.ti [] = flat (termP (xCache order c.M) (c.term e)) := by
      rw [← hF, coneFlat, getD_map _ _ _ _ default hti]; rfl
    refine ⟨hFe, hw, fun x hx => ⟨?_, ?_⟩⟩
    · rw [hFe] at hx; exact fst_lt_of_mem_flat _ x hx
    · rw [getD_map _ _ _ _ [] (by omega)] at hlt
      exact lt_of_le_flatMax _ x hx e.mu r hlt
  -- the dense array represents the sum of the certificate
  have hsum := denseSum_foldl q u r F L c.entries.toList (Array.replicate (55 * r ^ 4) 0) (fun e he x hx => by
    obtain ⟨_, _, hb⟩ := hent e he
    obtain ⟨hx1, hx2⟩ := hb x hx
    rw [Array.size_replicate]; exact idx_lt r x.1 _ hx1 hx2)
  rw [Array.foldl_toList, denseSum_replicate_zero, zero_add] at hsum
  have hz := denseSum_eq_zero q u r _ hzero
  unfold coneArray at hz
  rw [hz] at hsum
  -- each entry contributes  weight · u^μ · term
  have hterm : ∀ e ∈ c.entries.toList,
      (weight L e : ℝ) * ((F.getD e.ti []).map fun x => (x.2.2 : ℝ) * idxMono q u r (idx r x.1 (x.2.1.mul e.mu))).sum
        = (weight L e : ℝ) * (e.mu.eval u * termR order c.M u q (c.term e)) := by
    intro e he
    obtain ⟨hFe, _, hb⟩ := hent e he
    congr 1
    rw [List.map_congr_left (fun x hx => by
      obtain ⟨hx1, hx2⟩ := hb x hx
      simp only [UMono.lt, Bool.and_eq_true, decide_eq_true_eq] at hx2
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, _⟩ := hx2
      rw [idxMono_idx q u r x.1 _ hx1 h0 h1 h2])]
    rw [hFe, sum_map_flat, qeval_termP]
  rw [List.map_congr_left hterm] at hsum
  -- but every summand is non-negative and one is positive
  have hpos : 0 < (c.entries.toList.map fun e => (weight L e : ℝ) * (e.mu.eval u * termR order c.M u q (c.term e))).sum := by
    apply sum_pos_of_exists
    · intro e he
      have hw : (0 : ℝ) < weight L e := by exact_mod_cast (hent e he).2.1
      have hm := UMono.eval_pos u hu e.mu
      have ht := hall e (Array.mem_def.mpr he)
      unfold TermPos at ht
      split_ifs at ht
      · positivity
      · positivity
    · obtain ⟨e, he, hs⟩ := hstrict
      refine ⟨e, Array.mem_def.mp he, ?_⟩
      have hw : (0 : ℝ) < weight L e := by exact_mod_cast (hent e (Array.mem_def.mp he)).2.1
      have hm := UMono.eval_pos u hu e.mu
      have ht := hall e he
      unfold TermPos at ht
      simp only [hs, ↓reduceIte] at ht
      positivity
  linarith

end Soundness

/-! ### The cones of a case cover the chamber -/

section Cover

/-- `g` lies in the closed cone of `M`: `g = M u` for some `u ≥ 0` -/
def InCone (M : Array Int) (g : Fin 4 → ℝ) : Prop :=
  ∃ u : Fin 4 → ℝ, (∀ j, 0 ≤ u j) ∧ ∀ t : Fin 4, g t = gapR M u t

theorem getD_setCol (M : Array Int) (a : Nat) (v : List Int) (t j : Nat) (ht : t < 4) (hj : j < 4) :
    (setCol M a v).getD (4 * t + j) 0 = if j = a then v.getD t 0 else M.getD (4 * t + j) 0 := by
  rw [setCol, getD_ofFn _ _ _ (by omega)]
  have h1 : (4 * t + j) % 4 = j := by omega
  have h2 : (4 * t + j) / 4 = t := by omega
  simp only [h1, h2]

theorem gcdList_aux (l : List Int) (g0 : Nat) :
    (l.foldl (fun g x => Nat.gcd g x.natAbs) g0 ∣ g0 ∧ ∀ x ∈ l, l.foldl (fun g x => Nat.gcd g x.natAbs) g0 ∣ x.natAbs) ∧
    (l.foldl (fun g x => Nat.gcd g x.natAbs) g0 = 0 → g0 = 0 ∧ ∀ x ∈ l, x = 0) := by
  induction l generalizing g0 with
  | nil => simp
  | cons y l ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih (Nat.gcd g0 y.natAbs)
    simp only [List.foldl_cons]
    refine ⟨⟨h1.trans (Nat.gcd_dvd_left _ _), fun x hx => ?_⟩, fun h0 => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h1.trans (Nat.gcd_dvd_right _ _)
      · exact h2 x hx
    · obtain ⟨hg, hl⟩ := h3 h0
      rw [Nat.gcd_eq_zero_iff] at hg
      refine ⟨hg.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Int.natAbs_eq_zero.mp hg.2
      · exact hl x hx

theorem gcdList_dvd (l : List Int) (x : Int) (hx : x ∈ l) : (gcdList l : Int) ∣ x :=
  Int.ofNat_dvd_left.mpr ((gcdList_aux l 0).1.2 x hx)

theorem gcdList_pos (l : List Int) (x : Int) (hx : x ∈ l) (h : x ≠ 0) : 0 < gcdList l := by
  rcases Nat.eq_zero_or_pos (gcdList l) with h0 | h0
  · exact absurd ((gcdList_aux l 0).2 h0 |>.2 x hx) h
  · exact h0

/-- `Σ_{j<4} [j = a] x = x` -/
theorem ind4 (a : Nat) (ha : a < 4) (x : ℝ) :
    (if 0 = a then x else 0) + (if 1 = a then x else 0) + (if 2 = a then x else 0) + (if 3 = a then x else 0) = x := by
  interval_cases a <;> simp

theorem getD_mem_of_lt {α : Type*} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem getD_map_of_lt {α β : Type*} (l : List α) (f : α → β) (i : Nat) (d : α) (d' : β) (h : i < l.length) :
    (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

theorem sum_eq_zero_of_all {l : List Int} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl

/-- one bisection: a point of the closed cone of `M` lies in the closed cone of one of the two children -/
theorem split_cover (M : Array Int) (a b : Nat) (h : splitOk M a b = true) (g : Fin 4 → ℝ) (hg : InCone M g) :
    InCone (setCol M a (midpoint M a b)) g ∨ InCone (setCol M b (midpoint M a b)) g := by
  simp only [splitOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, ha⟩, hb⟩, hab⟩, _⟩, hsa⟩, hsb⟩ := h
  have hab' : a ≠ b := by simpa using hab
  obtain ⟨u, hu0, hgu⟩ := hg
  -- the midpoint: G mid = s_b col_a + s_a col_b
  have hlen : (midVec M a b).length = 4 := by simp [midVec]
  have hv : ∀ t, t < 4 → (midVec M a b).getD t 0 =
      M.getD (4 * t + a) 0 * (col M b).sum + M.getD (4 * t + b) 0 * (col M a).sum := by
    intro t ht; interval_cases t <;> rfl
  have hsum : (midVec M a b).sum = 2 * ((col M a).sum * (col M b).sum) := by
    simp only [midVec, col, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring
  have hGpos : 0 < gcdList (midVec M a b) := by
    rcases Nat.eq_zero_or_pos (gcdList (midVec M a b)) with h0 | h0
    · have hz := sum_eq_zero_of_all ((gcdList_aux (midVec M a b) 0).2 h0).2
      rw [hsum] at hz
      have : 0 < (col M a).sum * (col M b).sum := mul_pos hsa hsb
      omega
    · exact h0
  have hGr : (0 : ℝ) < (gcdList (midVec M a b) : ℝ) := by exact_mod_cast hGpos
  have hmid : ∀ t, t < 4 → ((midpoint M a b).getD t 0 : ℝ) =
      (((col M b).sum : ℝ) / (gcdList (midVec M a b) : ℝ)) * M.getD (4 * t + a) 0 +
      (((col M a).sum : ℝ) / (gcdList (midVec M a b) : ℝ)) * M.getD (4 * t + b) 0 := by
    intro t ht
    have hd : (gcdList (midVec M a b) : Int) ∣ (midVec M a b).getD t 0 :=
      gcdList_dvd _ _ (getD_mem_of_lt _ _ _ (by omega))
    have hm : (midpoint M a b).getD t 0 = (midVec M a b).getD t 0 / (gcdList (midVec M a b) : Int) := by
      rw [midpoint, getD_map_of_lt _ _ _ 0 _ (by omega)]
    rw [hm, Int.cast_div hd (by exact_mod_cast hGpos.ne'), hv t ht]
    push_cast
    field_simp
  have hal : (0 : ℝ) < ((col M b).sum : ℝ) / (gcdList (midVec M a b) : ℝ) := div_pos (by exact_mod_cast hsb) hGr
  have hbe : (0 : ℝ) < ((col M a).sum : ℝ) / (gcdList (midVec M a b) : ℝ) := div_pos (by exact_mod_cast hsa) hGr
  -- the generators c, d of u are traded for the midpoint
  have key : ∀ (c : Nat) (hc : c < 4) (d : Nat) (hd : d < 4), c ≠ d → ∀ (γ δ : ℝ), 0 < γ → 0 < δ →
      (∀ t, t < 4 → ((midpoint M a b).getD t 0 : ℝ) = γ * M.getD (4 * t + c) 0 + δ * M.getD (4 * t + d) 0) →
      u ⟨c, hc⟩ * δ ≤ u ⟨d, hd⟩ * γ → InCone (setCol M c (midpoint M a b)) g := by
    intro c hc d hd hcd γ δ hγ hδ hmid' hle
    have ht0 : γ * (u ⟨c, hc⟩ / γ) = u ⟨c, hc⟩ := by field_simp
    refine ⟨fun j => if j.val = c then u ⟨c, hc⟩ / γ else if j.val = d then u j - u ⟨c, hc⟩ / γ * δ else u j,
      ?_, ?_⟩
    · intro j
      simp only
      split_ifs with h1 h2
      · exact div_nonneg (hu0 _) hγ.le
      · have : u j = u ⟨d, hd⟩ := by congr 1; exact Fin.ext h2
        rw [this]
        have : u ⟨c, hc⟩ / γ * δ ≤ u ⟨d, hd⟩ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hγ]; linarith
        linarith
      · exact hu0 j
    · intro t
      rw [hgu t]
      have ht := t.isLt
      have hid : ∀ j : Fin 4, ((setCol M c (midpoint M a b)).getD (4 * t + j) 0 : ℝ) *
          (if j.val = c then u ⟨c, hc⟩ / γ else if j.val = d then u j - u ⟨c, hc⟩ / γ * δ else u j) =
          (M.getD (4 * t + j) 0 : ℝ) * u j +
          ((if j.val = c then ((midpoint M a b).getD t 0 : ℝ) * (u ⟨c, hc⟩ / γ) - M.getD (4 * t + c) 0 * u ⟨c, hc⟩
            else 0) +
           (if j.val = d then -((M.getD (4 * t + d) 0 : ℝ) * (u ⟨c, hc⟩ / γ) * δ) else 0)) := by
        intro j
        rw [getD_setCol M c _ t j ht j.isLt]
        by_cases h1 : j.val = c
        · have hj : j = ⟨c, hc⟩ := Fin.ext h1
          subst hj
          simp [hcd]
        · by_cases h2 : j.val = d
          · have hj : j = ⟨d, hd⟩ := Fin.ext h2
            subst hj
            simp [h1]; ring
          · simp [h1, h2]
      have e0 := hid 0
      have e1 := hid 1
      have e2 := hid 2
      have e3 := hid 3
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at e0 e1 e2 e3
      unfold gapR
      simp only [Nat.add_zero] at e0
      have i1 := ind4 c hc (((midpoint M a b).getD t 0 : ℝ) * (u ⟨c, hc⟩ / γ) - M.getD (4 * t + c) 0 * u ⟨c, hc⟩)
      have i2 := ind4 d hd (-((M.getD (4 * t + d) 0 : ℝ) * (u ⟨c, hc⟩ / γ) * δ))
      have hm := hmid' t ht
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3] at e3 ⊢
      have ht0 : γ * (u ⟨c, hc⟩ / γ) = u ⟨c, hc⟩ := by field_simp
      linear_combination (-1 : ℝ) * e0 - e1 - e2 - e3 - i1 - i2 - (u ⟨c, hc⟩ / γ) * hm -
        (M.getD (4 * t + c) 0 : ℝ) * ht0
  by_cases hle : u ⟨a, ha⟩ * (((col M a).sum : ℝ) / (gcdList (midVec M a b) : ℝ)) ≤
      u ⟨b, hb⟩ * (((col M b).sum : ℝ) / (gcdList (midVec M a b) : ℝ))
  · left
    exact key a ha b hb hab' _ _ hal hbe hmid hle
  · right
    refine key b hb a ha (Ne.symm hab') _ _ hbe hal (fun t ht => by rw [hmid t ht]; ring) ?_
    linarith

/-- every point of the closed cone of `M` lies in the closed cone of a leaf of a checked bisection tree -/
theorem checkTree_sound (cones : Array Cone) :
    ∀ (tr : CTree) (M : Array Int), checkTree cones tr M = true →
      ∀ g, InCone M g → ∃ k < cones.size, InCone (cones.getD k default).M g
  | .leaf k, M, h, g, hg => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨k, h.1, h.2 ▸ hg⟩
  | .split a b l r, M, h, g, hg => by
    simp only [checkTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hl⟩, hr⟩ := h
    rcases split_cover M a b hs g hg with h1 | h1
    · exact checkTree_sound cones l _ hl g h1
    · exact checkTree_sound cones r _ hr g h1

theorem inCone_I4 (g : Fin 4 → ℝ) (hg : ∀ t, 0 ≤ g t) : InCone I4 g := by
  refine ⟨g, hg, fun t => ?_⟩
  fin_cases t <;> simp [gapR, I4, Array.getD]

end Cover

/-! ### What a checked certificate proves -/

section Certificate

/-- the gaps `g : Fin 4 → ℝ` as a function on `ℕ` (zero from `4` on) -/
def gN (g : Fin 4 → ℝ) (t : Nat) : ℝ := if h : t < 4 then g ⟨t, h⟩ else 0

/-- the cone `c` of the chamber `order` holds no point at which all terms of its certificate are positive -/
def ConeRefuted (order : List Nat) (c : Cone) : Prop :=
  ∀ (q : Nat → ℝ) (u : Fin 4 → ℝ), (∀ j, 0 < u j) →
    ¬ ∀ e ∈ c.entries, TermPos (c.term e) (termR order c.M u q (c.term e))

/-- a case certified by cones: (1) every cone is refuted; (2) for every quadric `q`, an open set `U` of gap vectors
`g > 0` at each of which every term of every cone of the case is positive (non-negative for `R`, `S`) is empty.
(At a realization in this case the terms, being valid constraints of the case, are positive, and the gap vectors of
the realizations with a given quadric form an open set: so the case has no realization.) -/
def CaseRefuted (cs : Case) : Prop :=
  (∀ c ∈ cs.cones, ConeRefuted cs.order c) ∧
  ∀ (q : Nat → ℝ) (U : Set (Fin 4 → ℝ)), IsOpen U → (∀ g ∈ U, ∀ t, 0 < g t) →
    (∀ g ∈ U, ∀ c ∈ cs.cones, ∀ e ∈ c.entries, TermPos (c.term e) (termG cs.order (gN g) q (c.term e))) → U = ∅

/-- every case certified by cones, in every gauge of the file, is refuted (cases certified by toric charts,
`kind ≠ 1`, are not covered by this statement) -/
def CertRefuted (c : Cert) : Prop := ∀ p ∈ c.parts, ∀ cs ∈ p.cases, cs.kind = 1 → CaseRefuted cs

theorem gapR_add_const (M : Array Int) (u : Fin 4 → ℝ) (δ : ℝ) (t : Nat) :
    gapR M (fun j => u j + δ) t = gapR M u t + δ * gapR M (fun _ => 1) t := by
  simp only [gapR]; ring

theorem gapR_eq_gN (M : Array Int) (hM : M.size = 16) (u : Fin 4 → ℝ) :
    gapR M u = gN (fun t : Fin 4 => gapR M u t) := by
  funext t
  unfold gN
  split_ifs with h
  · rfl
  · have h0 : ∀ j, j < 4 → M.getD (4 * t + j) 0 = 0 := by
      intro j hj; simp [Array.getD, show ¬ (4 * t + j < M.size) by omega]
    have h00 : M.getD (4 * t) 0 = 0 := h0 0 (by norm_num)
    simp only [gapR, h00, h0 1 (by norm_num), h0 2 (by norm_num), h0 3 (by norm_num)]
    simp

theorem checkCase_sound (cs : Case) (h : checkCase cs = true) : CaseRefuted cs := by
  simp only [checkCase, Bool.and_eq_true, Array.all_eq_true'] at h
  obtain ⟨⟨_, hcones⟩, htree⟩ := h
  refine ⟨fun c hc q u hu => checkCone_sound cs.order c (hcones c hc) q u hu, ?_⟩
  intro q U hU hpos hterms
  rw [Set.eq_empty_iff_forall_notMem]
  intro g hg
  obtain ⟨k, hk, u, hu0, hgu⟩ :=
    checkTree_sound cs.cones cs.tree I4 htree g (inCone_I4 g (fun t => (hpos g hg t).le))
  set c := cs.cones.getD k default with hc
  have hcmem : c ∈ cs.cones := by
    have e : cs.cones.getD k default = cs.cones[k] := by simp [Array.getD, hk]
    rw [hc, e]; exact Array.getElem_mem hk
  have hchk := hcones c hcmem
  have hM : c.M.size = 16 := by
    unfold checkCone at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.1.1.1
  -- move the point into the open cone: u + δ
  let φ : ℝ → (Fin 4 → ℝ) := fun δ t => g t + δ * gapR c.M (fun _ => 1) t
  have hφ : Continuous φ := by
    apply continuous_pi; intro t; exact continuous_const.add (continuous_id.mul continuous_const)
  have h0 : (0 : ℝ) ∈ φ ⁻¹' U := by simp only [Set.mem_preimage, φ, zero_mul, add_zero]; exact hg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hφ) 0 h0
  have hδ : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  have hφU : φ (ε / 2) ∈ U := hball hδ
  have hu' : ∀ j, 0 < u j + ε / 2 := fun j => by linarith [hu0 j]
  apply checkCone_sound cs.order c hchk q (fun j => u j + ε / 2) hu'
  intro e he
  have := hterms _ hφU c hcmem e he
  have hg' : gN (φ (ε / 2)) = gapR c.M (fun j => u j + ε / 2) := by
    rw [gapR_eq_gN c.M hM]
    congr 1
    funext t
    simp only [φ, gapR_add_const, hgu t]
  rw [hg'] at this
  exact this

theorem checkCert_sound (c : Cert) (h : checkCert c = true) : CertRefuted c := by
  intro p hp cs hcs hk
  simp only [checkCert, Array.all_eq_true'] at h
  have := h p hp cs hcs
  simp only [hk, bne_self_eq_false, Bool.false_or] at this
  exact checkCase_sound cs this

/-- **The theorem used for every certificate**: the check of the string succeeds, so it encodes a certificate all of whose
cases by cones are refuted. -/
theorem checkStr_sound (s : String) (h : checkStr s = true) : ∃ c, parse s = some c ∧ CertRefuted c := by
  unfold checkStr at h
  split at h
  · rename_i c hc; exact ⟨c, hc, checkCert_sound c h⟩
  · exact absurd h (by simp)

end Certificate

end ProdCert
