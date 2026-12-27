import CircleCount.Data
import CircleCount.Bounds

/-!
# Bounds for the number of arrangements of 6 circles (OEIS A250001, a(6))

Facts established outside Lean (see REPORT): for every connected arrangement `T` of six
pseudocircles on the sphere (index `i < N`, enumeration order of `data/arr_6.txt`),
`orb T` is the number of its plane classes (orbits of `Aut T` on faces), and the status is
`1` if a circle witness was verified in exact integer arithmetic, `2` if `T` was proven
non-circularizable, `0` if undecided (0 arrangements).  Every plane arrangement of six
circles is either composed of pieces with at most five circles (counted exactly by the
Burnside tables `circUN/circOR`), or is a plane class of a connected circularizable sphere
6-arrangement.  Hence `a(6) = K6 + Σ_{T circularizable} orb T` with `K6 = 313978`.
-/

set_option linter.style.native false

namespace CircleCount

def N : ℕ := 609423
@[irreducible] def orbArr : Array ℕ := orbStr.toList.toArray.map (fun c => c.toNat - 48)
@[irreducible] def stArr : Array ℕ := statusStr.toList.toArray.map (fun c => c.toNat - 48)
def orbN (i : ℕ) : ℕ := orbArr.getD i 0
def orb (i : Fin N) : ℕ := orbN i

/-- validation: the pseudocircle composition reproduces the known sequence -/
theorem pseudo_counts :
    (List.range' 1 6).map (total pseudoUN pseudoOR) = [1, 3, 14, 173, 16977, 17552169] := by
  native_decide

/-- validation: OEIS A250001 for circles, n ≤ 5 -/
theorem circle_counts_le5 :
    (List.range' 1 5).map (total circUN circOR) = [1, 3, 14, 173, 16951] := by
  native_decide

/-- contribution of everything composed of at most five circles -/
def K6 : ℚ := total circUN circOR 6
theorem K6_eq : K6 = 313978 := by native_decide

def Kc : ℕ := 313978

-- list forms (efficiently evaluable by `native_decide`)
def allSum : ℕ := ((List.range N).map orbN).sum
def lowSum : ℕ := ((List.range N).map (fun i => if stArr.getD i 0 = 1 then orbN i else 0)).sum
def upSum : ℕ := ((List.range N).map (fun i => if stArr.getD i 0 ≠ 2 then orbN i else 0)).sum
theorem allSum_val : allSum = 17237691 := by native_decide
theorem lowSum_val : lowSum = 16985679 := by native_decide
theorem upSum_val : upSum = 16985679 := by native_decide

theorem orb_sum_all : (Finset.univ.sum orb : ℕ) = 17237691 :=
  (univ_sum_eq_list (M := N) orbN).trans allSum_val
theorem orb_sum_realized : (stEq stArr 1 : Finset (Fin N)).sum orb = 16985679 :=
  (stEq_sum_eq_list (M := N) stArr 1 orbN).trans lowSum_val
theorem orb_sum_notNC : (stNe stArr 2 : Finset (Fin N)).sum orb = 16985679 :=
  (stNe_sum_eq_list (M := N) stArr 2 orbN).trans upSum_val

/-- linearity check on pseudocircles: composed part + Σ orb over all connected 6-arrangements
equals the full pseudocircle count -/
theorem pseudo_linear :
    total (upto pseudoUN 5) (upto pseudoOR 5) 6 + (17237691 : ℚ) = 17552169 := by native_decide

/-- every realised arrangement is not proven non-circularizable (consistency of the data) -/
theorem realized_sub_notNC : (stEq stArr 1 : Finset (Fin N)) ⊆ stNe stArr 2 := stEq_one_sub_stNe_two stArr

/-- **Main theorem.** For the true set `S` of circularizable connected sphere 6-arrangements –
any `S` containing every arrangement with a verified circle witness and no arrangement proven
non-circularizable – the number `Kc + Σ_{T ∈ S} orb T` of arrangements of six circles satisfies
`17299657 ≤ a(6) ≤ 17299657`. -/
theorem a6_bounds (S : Finset (Fin N)) (h1 : stEq stArr 1 ⊆ S) (h2 : S ⊆ stNe stArr 2) :
    17299657 ≤ Kc + S.sum orb ∧ Kc + S.sum orb ≤ 17299657 := by
  have h := squeeze stArr orb Kc S h1 h2
  rw [orb_sum_realized, orb_sum_notNC] at h
  exact h

/-- With no undecided arrangement left the two bounds agree:
the lists of drawn and of excluded arrangements determine the number. -/
theorem a6_value (S : Finset (Fin N)) (h1 : stEq stArr 1 ⊆ S) (h2 : S ⊆ stNe stArr 2) :
    Kc + S.sum orb = 17299657 :=
  le_antisymm (a6_bounds S h1 h2).2 (a6_bounds S h1 h2).1

end CircleCount
