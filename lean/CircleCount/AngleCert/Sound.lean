import CircleCount.SixAngles
import CircleCount.AngleCert.Checker

/-!
# The checker for certificates of angle inequalities is sound

`CircleCount/AngleCert/Checker.lean` contains the program `checkAngle n regs c`: the list `regs` of numbers describes a
table of regions of `n` circles (`region`, `table` below), and `c` is a list of rows with multipliers; each row names
an inequality between the angles of the circles (see the head of that file).

`checkAngle_sound`: if the program accepts, the table has no drawing with `n` circles.
`checkAngle_sound6`, `not_drawable_of_all`: the same for six circles and for lists of tables.
`checkTable_sound`: the same for a table of six circles given as a set of sets.

The proof: a drawing gives angles with the properties of `anglesN` (`SixAngles.lean`).  The program has computed from
the table that the hypotheses of every row hold (`cross_sound`, `missing_sound`, `all8_sound`), so every row is a
positive number (`Row.val_pos`); their sum with the multipliers is positive (`certVal_pos`), and it is the value of
the linear form that the program has added up (`total_eval`), in which all angles cancel and the constant is not
positive.
-/

namespace CircleCount.AngleCert
open Real

/-! ## Tables as lists of numbers -/

/-- the region with the code `s`: inside the circles `i` for which bit `i` of `s` is set -/
def region (n s : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => s.testBit i.val = true

/-- the table with the regions of the list -/
def table (n : ℕ) (regs : List ℕ) : TableN n := (regs.map (region n)).toFinset

theorem mem_region {n s : ℕ} {l : Fin n} : l ∈ region n s ↔ s.testBit l.val = true := by
  simp [region]

theorem mem_table {n : ℕ} {regs : List ℕ} {t : Finset (Fin n)} :
    t ∈ table n regs ↔ ∃ s ∈ regs, region n s = t := by
  simp [table]

/-! ## What the rows mean -/

/-- the angle of the circles with the numbers `i`, `j` -/
noncomputable def ang {n : ℕ} (θ : Fin n → Fin n → ℝ) (i j : ℕ) : ℝ :=
  if h : i < n ∧ j < n then θ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- the angle of a region at a crossing: `x` for equal sides, `π - x` for different sides -/
noncomputable def sd (a b : Bool) (x : ℝ) : ℝ := if a = b then x else π - x

/-- the number that the row says is positive -/
noncomputable def Row.val {n : ℕ} (θ : Fin n → Fin n → ℝ) : Row → ℝ
  | .N i j k a b c => π - (sd a b (ang θ i j) + sd a c (ang θ i k) + sd b c (ang θ j k))
  | .K i j k a b c => sd a b (ang θ i j) + sd a c (ang θ i k) + sd b c (ang θ j k) - π
  | .lo i j => ang θ i j
  | .hi i j => π - ang θ i j

/-- the value of the sum of the rows -/
noncomputable def certVal {n : ℕ} (θ : Fin n → Fin n → ℝ) : Cert → ℝ
  | [] => 0
  | (w, r) :: c => w * r.val θ + certVal θ c

/-- the value of the variable with the number `p = n * i + j` -/
noncomputable def var {n : ℕ} (θ : Fin n → Fin n → ℝ) (p : ℕ) : ℝ := ang θ (p / n) (p % n)

/-- the value of a list of coefficients, the first one belonging to the variable `p` -/
noncomputable def evalCoef (v : ℕ → ℝ) : List Int → ℕ → ℝ
  | [], _ => 0
  | x :: l, p => x * v p + evalCoef v l (p + 1)

/-- the value of a linear form -/
noncomputable def Lin.eval (v : ℕ → ℝ) (L : Lin) : ℝ := L.const * π + evalCoef v L.coef 0

/-! ## The sum of the rows is computed correctly -/

theorem evalCoef_addAt (v : ℕ → ℝ) : ∀ (l : List Int) (q : ℕ) (c : Int) (p : ℕ),
    evalCoef v (addAt l q c) p = evalCoef v l p + c * v (p + q)
  | [], 0, c, p => by simp [addAt, evalCoef]
  | [], q + 1, c, p => by
    have ih := evalCoef_addAt v [] q c (p + 1)
    rw [show p + 1 + q = p + (q + 1) by omega] at ih
    simp only [addAt, evalCoef] at ih ⊢
    rw [ih]; simp
  | x :: l, 0, c, p => by simp [addAt, evalCoef]; ring
  | x :: l, q + 1, c, p => by
    have ih := evalCoef_addAt v l q c (p + 1)
    rw [show p + 1 + q = p + (q + 1) by omega] at ih
    simp only [addAt, evalCoef] at ih ⊢
    rw [ih]; ring

theorem evalCoef_zero (v : ℕ → ℝ) : ∀ (l : List Int) (p : ℕ), l.all (fun x => x == 0) = true → evalCoef v l p = 0
  | [], _, _ => rfl
  | x :: l, p, h => by
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [evalCoef, evalCoef_zero v l (p + 1) h.2, h.1]; simp

theorem var_idx {n : ℕ} (θ : Fin n → Fin n → ℝ) (i : ℕ) {j : ℕ} (hj : j < n) : var θ (n * i + j) = ang θ i j := by
  have hn : 0 < n := by omega
  rw [var, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, add_zero]

theorem sd_eq (a b : Bool) (x : ℝ) : sd a b x = (df a b : ℝ) * π + (sg a b : ℝ) * x := by
  cases a <;> cases b <;> simp [sd, sg, df] <;> ring

/-- the numbers of the circles of a row are in the range -/
def Row.wf (n : ℕ) : Row → Prop
  | .N _ j k _ _ _ => j < n ∧ k < n
  | .K _ j k _ _ _ => j < n ∧ k < n
  | .lo _ j => j < n
  | .hi _ j => j < n

theorem Row.wf_of_valid {n : ℕ} {regs : List ℕ} : ∀ {r : Row}, r.valid n regs = true → r.wf n
  | .N i j k a b c, h => by
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, by omega⟩
  | .K i j k a b c, h => by
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, by omega⟩
  | .lo i j, h => by
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  | .hi i j, h => by
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2

theorem Row.eval_add {n : ℕ} (θ : Fin n → Fin n → ℝ) (w : ℕ) (L : Lin) :
    ∀ {r : Row}, r.wf n → (r.add n w L).eval (var θ) = L.eval (var θ) + w * r.val θ
  | .N i j k a b c, h => by
    simp only [Row.add, Lin.eval, evalCoef_addAt, zero_add, var_idx θ i h.1, var_idx θ i h.2, var_idx θ j h.2,
      Row.val, sd_eq]
    push_cast; ring
  | .K i j k a b c, h => by
    simp only [Row.add, Lin.eval, evalCoef_addAt, zero_add, var_idx θ i h.1, var_idx θ i h.2, var_idx θ j h.2,
      Row.val, sd_eq]
    push_cast; ring
  | .lo i j, h => by
    simp only [Row.add, Lin.eval, evalCoef_addAt, zero_add, var_idx θ i h, Row.val]
    push_cast; ring
  | .hi i j, h => by
    simp only [Row.add, Lin.eval, evalCoef_addAt, zero_add, var_idx θ i h, Row.val]
    push_cast; ring

theorem total_eval {n : ℕ} (θ : Fin n → Fin n → ℝ) : ∀ (c : Cert) (L : Lin), (∀ wr ∈ c, wr.2.wf n) →
    (total n c L).eval (var θ) = L.eval (var θ) + certVal θ c
  | [], L, _ => by simp [total, certVal]
  | (w, r) :: c, L, h => by
    rw [total, total_eval θ c _ fun wr hwr => h wr (List.mem_cons_of_mem _ hwr),
      Row.eval_add θ w L (h (w, r) List.mem_cons_self), certVal]
    ring

/-! ## The rows hold for every drawing -/

/-- the set of those of the circles `i, j, k` that are marked by `a, b, c` -/
def pick {n : ℕ} (i j k : Fin n) (a b c : Bool) : Finset (Fin n) :=
  ({i, j, k} : Finset (Fin n)).filter fun l => (l = i ∧ a = true) ∨ (l = j ∧ b = true) ∨ (l = k ∧ c = true)

section
variable {n : ℕ} {regs : List ℕ}

theorem cross_sound {i j : ℕ} (hi : i < n) (hj : j < n) (h : cross regs i j = true) :
    CrossN (table n regs) ⟨i, hi⟩ ⟨j, hj⟩ := by
  intro u hu
  have key : ∀ a b : Bool, ∃ s ∈ regs, s.testBit i = a ∧ s.testBit j = b := by
    simp only [cross, occ2, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩ := h
    intro a b
    cases a <;> cases b <;> assumption
  obtain ⟨s, hs, ha, hb⟩ := key (decide ((⟨i, hi⟩ : Fin n) ∈ u)) (decide ((⟨j, hj⟩ : Fin n) ∈ u))
  refine ⟨region n s, mem_table.2 ⟨s, hs, rfl⟩, ?_⟩
  ext l
  simp only [Finset.mem_inter, mem_region, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hl, rfl | rfl⟩
    · exact of_decide_eq_true (ha.symm.trans hl)
    · exact of_decide_eq_true (hb.symm.trans hl)
  · intro hl
    have := hu hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨ha.trans (decide_eq_true hl), Or.inl rfl⟩
    · exact ⟨hb.trans (decide_eq_true hl), Or.inr rfl⟩

theorem all8_sound {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (h : all8 regs i j k = true) :
    AllEightN (table n regs) ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ := by
  intro u hu
  have key : ∀ a b c : Bool, ∃ s ∈ regs, s.testBit i = a ∧ s.testBit j = b ∧ s.testBit k = c := by
    simp only [all8, occ3, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    intro a b c
    cases a <;> cases b <;> cases c <;> assumption
  obtain ⟨s, hs, ha, hb, hc⟩ := key (decide ((⟨i, hi⟩ : Fin n) ∈ u)) (decide ((⟨j, hj⟩ : Fin n) ∈ u))
    (decide ((⟨k, hk⟩ : Fin n) ∈ u))
  refine ⟨region n s, mem_table.2 ⟨s, hs, rfl⟩, ?_⟩
  ext l
  simp only [Finset.mem_inter, mem_region, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hl, rfl | rfl | rfl⟩
    · exact of_decide_eq_true (ha.symm.trans hl)
    · exact of_decide_eq_true (hb.symm.trans hl)
    · exact of_decide_eq_true (hc.symm.trans hl)
  · intro hl
    have := hu hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact ⟨ha.trans (decide_eq_true hl), Or.inl rfl⟩
    · exact ⟨hb.trans (decide_eq_true hl), Or.inr (Or.inl rfl)⟩
    · exact ⟨hc.trans (decide_eq_true hl), Or.inr (Or.inr rfl)⟩

theorem pick_subset (i j k : Fin n) (a b c : Bool) : pick i j k a b c ⊆ {i, j, k} := Finset.filter_subset _ _

theorem mem_pick {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b c : Bool) :
    (i ∈ pick i j k a b c ↔ a = true) ∧ (j ∈ pick i j k a b c ↔ b = true) ∧ (k ∈ pick i j k a b c ↔ c = true) := by
  simp [pick, hij, hij.symm, hjk, hjk.symm, hik, hik.symm]

theorem sideN_pick {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b c : Bool) (x : ℝ) :
    sideN (pick i j k a b c) i j x = sd a b x ∧ sideN (pick i j k a b c) i k x = sd a c x ∧
      sideN (pick i j k a b c) j k x = sd b c x := by
  obtain ⟨hi, hj, hk⟩ := mem_pick hij hjk hik a b c
  simp only [sideN, sd, hi, hj, hk]
  cases a <;> cases b <;> cases c <;> simp

theorem missing_sound {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {a b c : Bool} (h : occ3 regs i j k a b c = false) :
    MissingN (table n regs) ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ (pick ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ a b c) := by
  intro t ht e
  obtain ⟨s, hs, rfl⟩ := mem_table.1 ht
  obtain ⟨pi, pj, pk⟩ := mem_pick (i := (⟨i, hi⟩ : Fin n)) (j := ⟨j, hj⟩) (k := ⟨k, hk⟩)
    (by simpa using hij) (by simpa using hjk) (by simpa using hik) a b c
  rw [← e] at pi pj pk
  simp only [Finset.mem_inter, mem_region, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
    and_true] at pi pj pk
  have : occ3 regs i j k a b c = true := by
    simp only [occ3, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨s, hs, ⟨Bool.eq_iff_iff.2 pi, Bool.eq_iff_iff.2 pj⟩, Bool.eq_iff_iff.2 pk⟩
  rw [h] at this
  exact Bool.false_ne_true this

/-- a valid row holds for the angles of a drawing -/
theorem Row.val_pos {θ : Fin n → Fin n → ℝ}
    (bound : ∀ i j, i ≠ j → CrossN (table n regs) i j → 0 < θ i j ∧ θ i j < π)
    (missing : ∀ i j k m, i ≠ j → j ≠ k → i ≠ k → CrossN (table n regs) i j → CrossN (table n regs) i k →
      CrossN (table n regs) j k → m ⊆ {i, j, k} → MissingN (table n regs) i j k m →
      sideN m i j (θ i j) + sideN m i k (θ i k) + sideN m j k (θ j k) < π)
    (eight : ∀ i j k m, i ≠ j → j ≠ k → i ≠ k → AllEightN (table n regs) i j k →
      π < sideN m i j (θ i j) + sideN m i k (θ i k) + sideN m j k (θ j k)) :
    ∀ {r : Row}, r.valid n regs = true → 0 < r.val θ
  | .N i j k a b c, h => by
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hij, hjk⟩, hk⟩, cij⟩, cik⟩, cjk⟩, hm⟩ := h
    have hj : j < n := by omega
    have hi : i < n := by omega
    have nij : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := by simp; omega
    have njk : (⟨j, hj⟩ : Fin n) ≠ ⟨k, hk⟩ := by simp; omega
    have nik : (⟨i, hi⟩ : Fin n) ≠ ⟨k, hk⟩ := by simp; omega
    have := missing ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ _ nij njk nik (cross_sound hi hj cij) (cross_sound hi hk cik)
      (cross_sound hj hk cjk) (pick_subset _ _ _ a b c)
      (missing_sound hi hj hk (by omega) (by omega) (by omega) hm)
    obtain ⟨e₁, -, -⟩ := sideN_pick nij njk nik a b c (θ ⟨i, hi⟩ ⟨j, hj⟩)
    obtain ⟨-, e₂, -⟩ := sideN_pick nij njk nik a b c (θ ⟨i, hi⟩ ⟨k, hk⟩)
    obtain ⟨-, -, e₃⟩ := sideN_pick nij njk nik a b c (θ ⟨j, hj⟩ ⟨k, hk⟩)
    rw [e₁, e₂, e₃] at this
    simp only [Row.val, ang, hi, hj, hk, and_self, dite_true]
    linarith
  | .K i j k a b c, h => by
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hij, hjk⟩, hk⟩, h8⟩ := h
    have hj : j < n := by omega
    have hi : i < n := by omega
    have nij : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := by simp; omega
    have njk : (⟨j, hj⟩ : Fin n) ≠ ⟨k, hk⟩ := by simp; omega
    have nik : (⟨i, hi⟩ : Fin n) ≠ ⟨k, hk⟩ := by simp; omega
    have := eight ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ (pick ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ a b c) nij njk nik (all8_sound hi hj hk h8)
    obtain ⟨e₁, -, -⟩ := sideN_pick nij njk nik a b c (θ ⟨i, hi⟩ ⟨j, hj⟩)
    obtain ⟨-, e₂, -⟩ := sideN_pick nij njk nik a b c (θ ⟨i, hi⟩ ⟨k, hk⟩)
    obtain ⟨-, -, e₃⟩ := sideN_pick nij njk nik a b c (θ ⟨j, hj⟩ ⟨k, hk⟩)
    rw [e₁, e₂, e₃] at this
    simp only [Row.val, ang, hi, hj, hk, and_self, dite_true]
    linarith
  | .lo i j, h => by
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hij, hj⟩, cij⟩ := h
    have hi : i < n := by omega
    have := bound ⟨i, hi⟩ ⟨j, hj⟩ (by simp; omega) (cross_sound hi hj cij)
    simp only [Row.val, ang, hi, hj, and_self, dite_true]
    exact this.1
  | .hi i j, h => by
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hij, hj⟩, cij⟩ := h
    have hi : i < n := by omega
    have := bound ⟨i, hi⟩ ⟨j, hj⟩ (by simp; omega) (cross_sound hi hj cij)
    simp only [Row.val, ang, hi, hj, and_self, dite_true]
    linarith [this.2]

theorem certVal_nonneg {θ : Fin n → Fin n → ℝ} (pos : ∀ {r : Row}, r.valid n regs = true → 0 < r.val θ) :
    ∀ c : Cert, (∀ wr ∈ c, wr.2.valid n regs = true) → 0 ≤ certVal θ c
  | [], _ => le_rfl
  | (w, r) :: c, h => by
    have h₁ := pos (h (w, r) List.mem_cons_self)
    have h₂ := certVal_nonneg pos c fun wr hwr => h wr (List.mem_cons_of_mem _ hwr)
    rw [certVal]
    positivity

theorem certVal_pos {θ : Fin n → Fin n → ℝ} (pos : ∀ {r : Row}, r.valid n regs = true → 0 < r.val θ) :
    ∀ c : Cert, (∀ wr ∈ c, wr.2.valid n regs = true) → c.any (fun wr => decide (0 < wr.1)) = true →
      0 < certVal θ c
  | [], _, h => by simp at h
  | (w, r) :: c, h, hw => by
    have h₁ := pos (h (w, r) List.mem_cons_self)
    have hc : ∀ wr ∈ c, wr.2.valid n regs = true := fun wr hwr => h wr (List.mem_cons_of_mem _ hwr)
    rw [certVal]
    rw [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hw
    rcases hw with hw | hw
    · have : (0 : ℝ) < w := by exact_mod_cast hw
      have := certVal_nonneg pos c hc
      positivity
    · have := certVal_pos pos c hc hw
      positivity

/-- **Soundness of the checker.**  A table with a certificate has no drawing with `n` circles. -/
theorem checkAngle_sound (n : ℕ) (regs : List ℕ) (c : Cert) (h : checkAngle n regs c = true) :
    ¬ DrawableN (table n regs) := by
  intro hd
  obtain ⟨θ, -, bound, missing, eight⟩ := anglesN hd
  simp only [checkAngle, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv, hw⟩, hc⟩, hz⟩ := h
  rw [List.all_eq_true] at hv
  have pos := certVal_pos (fun {r} => Row.val_pos bound missing eight (r := r)) c hv hw
  have e := total_eval θ c ⟨0, []⟩ fun wr hwr => Row.wf_of_valid (hv wr hwr)
  rw [Lin.eval, Lin.eval, evalCoef_zero _ _ _ hz] at e
  have : ((total n c ⟨0, []⟩).const : ℝ) ≤ 0 := by exact_mod_cast hc
  have := mul_nonneg_of_nonpos_of_nonpos this (neg_nonpos.2 pi_pos.le)
  simp only [evalCoef, Int.cast_zero, zero_mul, add_zero, zero_add] at e
  linarith

/-- The same for six circles, with the definition written out in `SixAngles.lean`. -/
theorem checkAngle_sound6 (regs : List ℕ) (c : Cert) (h : checkAngle 6 regs c = true) :
    ¬ Drawable6 (table 6 regs) :=
  checkAngle_sound 6 regs c h

end

/-! ## The checker for a table given as a set of sets -/

/-- every set of circles is the region of a number below 64 -/
theorem region_surj6 : ∀ t : Finset (Fin 6), ∃ s < 64, region 6 s = t := by decide +kernel

/-- the codes of the regions of a table of six circles -/
def codes6 (T : Table6) : List ℕ := (List.range 64).filter fun s => region 6 s ∈ T

theorem table_codes6 (T : Table6) : table 6 (codes6 T) = T := by
  ext t
  rw [mem_table]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact of_decide_eq_true (List.mem_filter.1 hs).2
  · intro ht
    obtain ⟨s, hs, rfl⟩ := region_surj6 t
    exact ⟨s, List.mem_filter.2 ⟨List.mem_range.2 hs, decide_eq_true ht⟩, rfl⟩

/-- the checker for a table of six circles given as a set of sets -/
def checkTable (T : Table6) (c : Cert) : Bool := checkAngle 6 (codes6 T) c

/-- **Soundness in terms of the table**: a table of six circles with a certificate has no drawing. -/
theorem checkTable_sound (T : Table6) (c : Cert) (h : checkTable T c = true) : ¬ Drawable6 T := by
  have := checkAngle_sound6 (codes6 T) c h
  rwa [table_codes6] at this

/-! ## Lists of arrangements of six circles with certificates -/

/-- the table of regions of the entry -/
def Entry.table (e : Entry) : Table6 := AngleCert.table 6 e.regs

theorem Entry.not_drawable {e : Entry} (h : e.check = true) : ¬ Drawable6 e.table :=
  checkAngle_sound6 e.regs e.cert h

/-- If the checker accepts all entries of a list, none of their tables can be drawn with six circles. -/
theorem not_drawable_of_all {l : List Entry} (h : l.all Entry.check = true) : ∀ e ∈ l, ¬ Drawable6 e.table :=
  fun e he => Entry.not_drawable (List.all_eq_true.1 h e he)

end CircleCount.AngleCert
