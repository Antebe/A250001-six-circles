/-!
# A checker for certificates of angle inequalities: the program

This file does not use Mathlib; it contains only the program that the kernel of Lean runs on the data.  What the
program proves is shown in `CircleCount/AngleCert/Sound.lean`.

A table of regions of `n` circles is given by a list of numbers: the number `s` stands for the region inside the
circles `i` for which bit `i` of `s` is set.

A drawing of the table gives an angle `θ i j` in `(0, π)` for any two circles that cross in the table.
A certificate is a list of rows with natural numbers as multipliers.  Each row names one strict inequality between
the angles that holds for every drawing:

* `N i j k a b c`: the circles `i < j < k` cross pairwise and no region has the sides `a, b, c` (`true` for
  inside); then the three angles of that kind of region have a sum `< π`;
* `K i j k a b c`: all eight kinds of regions of `i < j < k` occur; then the three angles of the kind `a, b, c`
  have a sum `> π`;
* `lo i j`, `hi i j`: the circles `i < j` cross; then `0 < θ i j` and `θ i j < π`.

`checkAngle n regs c` computes from the table that every row is valid, adds the rows up with their multipliers and
tests that all angles cancel, that the constant has the wrong sign and that some multiplier is positive.
Nothing about a row is taken from the certificate except its name.
-/

namespace CircleCount.AngleCert

/-- one inequality; see the head of the file -/
inductive Row where
  | N (i j k : Nat) (a b c : Bool)
  | K (i j k : Nat) (a b c : Bool)
  | lo (i j : Nat)
  | hi (i j : Nat)

/-- rows with multipliers -/
abbrev Cert := List (Nat × Row)

/-- some region has the sides `a`, `b` of the circles `i`, `j` -/
def occ2 (regs : List Nat) (i j : Nat) (a b : Bool) : Bool :=
  regs.any fun s => s.testBit i == a && s.testBit j == b

/-- some region has the sides `a`, `b`, `c` of the circles `i`, `j`, `k` -/
def occ3 (regs : List Nat) (i j k : Nat) (a b c : Bool) : Bool :=
  regs.any fun s => s.testBit i == a && s.testBit j == b && s.testBit k == c

/-- all four kinds of regions of `i`, `j` occur -/
def cross (regs : List Nat) (i j : Nat) : Bool :=
  occ2 regs i j false false && occ2 regs i j false true && occ2 regs i j true false && occ2 regs i j true true

/-- all eight kinds of regions of `i`, `j`, `k` occur -/
def all8 (regs : List Nat) (i j k : Nat) : Bool :=
  occ3 regs i j k false false false && occ3 regs i j k false false true &&
  occ3 regs i j k false true false && occ3 regs i j k false true true &&
  occ3 regs i j k true false false && occ3 regs i j k true false true &&
  occ3 regs i j k true true false && occ3 regs i j k true true true

/-- the row holds for every drawing of the table -/
def Row.valid (n : Nat) (regs : List Nat) : Row → Bool
  | .N i j k a b c => decide (i < j) && decide (j < k) && decide (k < n) && cross regs i j && cross regs i k &&
      cross regs j k && !occ3 regs i j k a b c
  | .K i j k _ _ _ => decide (i < j) && decide (j < k) && decide (k < n) && all8 regs i j k
  | .lo i j => decide (i < j) && decide (j < n) && cross regs i j
  | .hi i j => decide (i < j) && decide (j < n) && cross regs i j

/-- A linear form in the angles: `const * π` plus the sum of `coef[n * i + j] * θ i j`. -/
structure Lin where
  const : Int
  coef : List Int

/-- add `c` to the entry `q` of a list -/
def addAt : List Int → Nat → Int → List Int
  | [], 0, c => [c]
  | [], q + 1, c => 0 :: addAt [] q c
  | x :: l, 0, c => (x + c) :: l
  | x :: l, q + 1, c => x :: addAt l q c

/-- the angle of a region at a crossing is `df * π + sg * θ`: `θ` for equal sides, `π - θ` for different sides -/
def sg (a b : Bool) : Int := if a == b then 1 else -1

/-- see `sg` -/
def df (a b : Bool) : Int := if a == b then 0 else 1

/-- add `w` times the row, written as "form `> 0`", to a linear form -/
def Row.add (n : Nat) (w : Nat) (L : Lin) : Row → Lin
  | .N i j k a b c => ⟨L.const + w * (1 - df a b - df a c - df b c),
      addAt (addAt (addAt L.coef (n * i + j) (-(w * sg a b))) (n * i + k) (-(w * sg a c)))
        (n * j + k) (-(w * sg b c))⟩
  | .K i j k a b c => ⟨L.const + w * (df a b + df a c + df b c - 1),
      addAt (addAt (addAt L.coef (n * i + j) (w * sg a b)) (n * i + k) (w * sg a c)) (n * j + k) (w * sg b c)⟩
  | .lo i j => ⟨L.const, addAt L.coef (n * i + j) w⟩
  | .hi i j => ⟨L.const + w, addAt L.coef (n * i + j) (-w)⟩

/-- the sum of the rows of a certificate with their multipliers -/
def total (n : Nat) : Cert → Lin → Lin
  | [], L => L
  | (w, r) :: c, L => total n c (r.add n w L)

/-- **The checker.**  All rows are valid for the table, some multiplier is positive, and in the sum of the rows
all angles cancel while the constant is not positive. -/
def checkAngle (n : Nat) (regs : List Nat) (c : Cert) : Bool :=
  c.all (fun wr => wr.2.valid n regs) && c.any (fun wr => decide (0 < wr.1)) &&
    decide ((total n c ⟨0, []⟩).const ≤ 0) && (total n c ⟨0, []⟩).coef.all (fun x => x == 0)

/-! ## Lists of arrangements of six circles with certificates -/

/-- An arrangement of six circles with a certificate: its number in the list of arrangements (not used by Lean),
the codes of its regions, and the rows with their multipliers. -/
structure Entry where
  index : Nat
  regs : List Nat
  cert : Cert

/-- the checker accepts the certificate of the entry -/
def Entry.check (e : Entry) : Bool := checkAngle 6 e.regs e.cert

/-- the certificate of the entry uses a row `K` (an inequality for three circles with all eight kinds of regions) -/
def Entry.usesK (e : Entry) : Bool :=
  e.cert.any fun wr => match wr.2 with
    | .K .. => true
    | _ => false

/-- the numbers of a list increase -/
def increasing : List Nat → Bool
  | a :: b :: l => decide (a < b) && increasing (b :: l)
  | _ => true

end CircleCount.AngleCert
