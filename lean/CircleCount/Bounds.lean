import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# The bounding argument (no computation)

`a(6) = K + Σ_{T ∈ S} orb T`, where `S` is the (unknown) set of circularizable connected
sphere arrangements of six pseudocircles.  If `S` contains every arrangement with a verified
circle witness (status `1`) and no arrangement proven non-circularizable (status `2`), the
count is squeezed between the two explicit sums below.
-/

namespace CircleCount

/-- indices whose status entry equals `v` -/
def stEq {M : ℕ} (a : Array ℕ) (v : ℕ) : Finset (Fin M) := Finset.univ.filter (fun i => a.getD i 0 = v)
/-- indices whose status entry differs from `v` -/
def stNe {M : ℕ} (a : Array ℕ) (v : ℕ) : Finset (Fin M) := Finset.univ.filter (fun i => a.getD i 0 ≠ v)

theorem stEq_one_sub_stNe_two {M : ℕ} (a : Array ℕ) : (stEq a 1 : Finset (Fin M)) ⊆ stNe a 2 := by
  intro i
  simp only [stEq, stNe, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h
  rw [h]
  decide

/-- squeeze lemma: any `S` with `stEq a 1 ⊆ S ⊆ stNe a 2` -/
theorem squeeze {M : ℕ} (a : Array ℕ) (f : Fin M → ℕ) (K : ℕ) (S : Finset (Fin M))
    (h1 : stEq a 1 ⊆ S) (h2 : S ⊆ stNe a 2) :
    K + (stEq a 1).sum f ≤ K + S.sum f ∧ K + S.sum f ≤ K + (stNe a 2).sum f :=
  ⟨Nat.add_le_add_left (Finset.sum_le_sum_of_subset h1) _,
   Nat.add_le_add_left (Finset.sum_le_sum_of_subset h2) _⟩

/-- if no entry is undecided (`0`), lower and upper sums agree: the count is exact -/
theorem exact_of_decided {M : ℕ} (a : Array ℕ) (f : Fin M → ℕ)
    (h : ∀ i : Fin M, a.getD i 0 = 1 ∨ a.getD i 0 = 2) :
    (stEq a 1 : Finset (Fin M)) = stNe a 2 := by
  ext i
  simp only [stEq, stNe, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases h i with h | h <;> rw [h] <;> decide

/-- a `Finset.range` sum as a list sum (for efficient evaluation) -/
theorem range_sum_eq_list (h : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, h i) = ((List.range n).map h).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem univ_sum_eq_list {M : ℕ} (g : ℕ → ℕ) :
    (Finset.univ.sum (fun i : Fin M => g i)) = ((List.range M).map g).sum := by
  rw [Fin.sum_univ_eq_sum_range g M, range_sum_eq_list]

theorem stEq_sum_eq_list {M : ℕ} (a : Array ℕ) (v : ℕ) (g : ℕ → ℕ) :
    ((stEq a v : Finset (Fin M)).sum (fun i => g i)) =
      ((List.range M).map (fun i => if a.getD i 0 = v then g i else 0)).sum := by
  unfold stEq
  rw [Finset.sum_filter]
  exact univ_sum_eq_list (fun i => if a.getD i 0 = v then g i else 0)

theorem stNe_sum_eq_list {M : ℕ} (a : Array ℕ) (v : ℕ) (g : ℕ → ℕ) :
    ((stNe a v : Finset (Fin M)).sum (fun i => g i)) =
      ((List.range M).map (fun i => if a.getD i 0 ≠ v then g i else 0)).sum := by
  unfold stNe
  rw [Finset.sum_filter]
  exact univ_sum_eq_list (fun i => if a.getD i 0 ≠ v then g i else 0)

end CircleCount
