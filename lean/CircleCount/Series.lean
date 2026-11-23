import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

/-!
# Exact Burnside / Pólya composition for plane arrangements of pseudocircles

A (plane) arrangement is a multiset of *items*; an item is a connected plane
arrangement whose inner faces are filled with arbitrary arrangements.
A connected plane class is a pair (sphere arrangement `S`, outer face `f`) up to
`Aut(S)`.  With `Stab(f) ≤ Aut(S)` acting on the inner faces, Burnside's lemma gives
the number of filled items as an average over `Stab(f)` of products over cycles.
The tables below store, for every number of curves `n`, the aggregated weights
`Σ 1/|Stab|` of every *cycle signature*:
* `Term.R cyc` – an orientation preserving element with cycle lengths `cyc` on inner faces,
* `Term.M fix two` – a reflection with `fix` fixed and `two` swapped pairs of inner faces.
Unoriented totals are `(oriented + achiral)/2`.
All arithmetic is exact over `ℚ`, truncated at degree `D - 1 = 6`.
-/

namespace CircleCount

inductive Term where
  | R (cyc : List ℕ)
  | M (fix two : ℕ)

abbrev Tables := List (ℕ × List (Term × ℚ))

def D : ℕ := 7

/-- truncated power series, coefficients `0 … D-1` -/
abbrev Ser := List ℚ

def coef (a : Ser) (i : ℕ) : ℚ := a.getD i 0
def mk (f : ℕ → ℚ) : Ser := (List.range D).map f
def one : Ser := mk (fun i => if i = 0 then 1 else 0)
def zero : Ser := mk (fun _ => 0)
def add (a b : Ser) : Ser := mk (fun i => coef a i + coef b i)
def smul (c : ℚ) (a : Ser) : Ser := mk (fun i => c * coef a i)
def mul (a b : Ser) : Ser :=
  mk (fun m => ((List.range (m + 1)).map (fun i => coef a i * coef b (m - i))).sum)
/-- `a(x^k)` -/
def sub (a : Ser) (k : ℕ) : Ser := mk (fun m => if 0 < k ∧ m % k = 0 then coef a (m / k) else 0)
def pw (a : Ser) : ℕ → Ser
  | 0 => one
  | n + 1 => mul (pw a n) a
/-- multiplication by `x^n` -/
def shift (a : Ser) (n : ℕ) : Ser := mk (fun m => if n ≤ m then coef a (m - n) else 0)

/-- `exp L` for `L(0) = 0`, via `m E_m = Σ_{k=1}^m k L_k E_{m-k}` -/
def expS (L : Ser) : Ser := Id.run do
  let mut E : Array ℚ := #[1]
  for m in [1:D] do
    let s := ((List.range m).map (fun j => ((j + 1 : ℕ) : ℚ) * coef L (j + 1) * E.getD (m - (j + 1)) 0)).sum
    E := E.push (s / (m : ℚ))
  return E.toList

def evalTerm (Fo Fa : Ser) : Term → Ser
  | .R cyc => cyc.foldl (fun acc c => mul acc (sub Fo c)) one
  | .M fix two => mul (pw Fa fix) (pw (sub Fo 2) two)

def evalTables (T : Tables) (Fo Fa : Ser) : Ser :=
  T.foldl (fun acc p => add acc (shift (p.2.foldl (fun a tw => add a (smul tw.2 (evalTerm Fo Fa tw.1))) zero) p.1)) zero

/-- one round of the fixed point `F = MSET(items(F))` (oriented `Fo`, achiral `Fa`) -/
def step (UN OR : Tables) (p : Ser × Ser) : Ser × Ser :=
  let Io := evalTables OR p.1 p.2
  let Iu := evalTables UN p.1 p.2
  let Ia := add (smul 2 Iu) (smul (-1) Io)
  let ks := List.range' 1 (D - 1)
  let Lo := ks.foldl (fun acc (k : ℕ) => add acc (smul (1 / (k : ℚ)) (sub Io k))) zero
  let La := ks.foldl (fun acc (k : ℕ) => add acc (add (smul (1 / (k : ℚ)) (sub Ia k))
              (smul (1 / (2 * (k : ℚ))) (add (sub Io (2 * k)) (smul (-1) (sub Ia (2 * k))))))) zero
  (expS Lo, expS La)

def solve (UN OR : Tables) : Ser × Ser := (step UN OR)^[D + 1] (one, one)

/-- number of arrangements of `n` curves in the plane, mirror images identified -/
def total (UN OR : Tables) (n : ℕ) : ℚ := (coef (solve UN OR).1 n + coef (solve UN OR).2 n) / 2

/-- restrict tables to items with at most `m` curves -/
def upto (T : Tables) (m : ℕ) : Tables := T.filter (fun p => p.1 ≤ m)

end CircleCount
