/-!
# Product-relaxation certificates: the executable checker

This module contains only computable definitions and no Mathlib, it is what `native_decide` runs.
The semantics (real numbers) and the soundness proof are in `CircleCount.ProdCert.Sound`.

Setting (see `check/first/prodverify.py`).  Planes `0..3` are the coordinate planes, plane `4` is `(1,1,1,1)`,
plane `5` is `H5 = G5(order) g`, `g` the four gaps of the chamber `order`, and on the cone of a certificate
`g = M u` (`u > 0`).  `X_t` is the cofactor vector of three planes (a triple point).  A quadric has 10
coefficients `q`, `Q(x, y) = Σ_{a ≤ b} q_ab (x_a y_b + x_b y_a)` (`a < b`), `+ q_aa x_a y_a`.  The terms of a
certificate are quadratic forms in `q` whose coefficients are polynomials in `u`.  A cone certificate is a list
of entries `(term, μ, c)`, `c > 0`, and the claim is the polynomial identity `Σ c u^μ term(q; M u) = 0`.

Polynomials in `u` are lists of (monomial, integer coefficient), normalised by sorting and merging.  A quadratic
form in `q` is an array of 55 such polynomials (the coefficients of `q_i q_j`, `i ≤ j`, order `QQ`).  The identity
of a cone is expanded into a dense array of integers indexed by (q-monomial, u-monomial).
-/

namespace ProdCert

/-! ### Index tables of prodverify.py -/

/-- `PAIRS`: the coefficient `n` of the quadric is `q_ab`, `a = pairA n`, `b = pairB n` -/
def pairA (n : Nat) : Nat := [0, 0, 0, 0, 1, 1, 1, 2, 2, 3].getD n 0
/-- `PAIRS`, second index -/
def pairB (n : Nat) : Nat := [0, 1, 2, 3, 1, 2, 3, 2, 3, 3].getD n 0

/-- `QQ`: the quadratic monomial `n` is `q_i q_j`, `i = qqA n ≤ j = qqB n` -/
def qqA (n : Nat) : Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3,
   4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 8, 8, 9].getD n 0
/-- `QQ`, second index -/
def qqB (n : Nat) : Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2, 3, 4, 5, 6, 7, 8, 9, 3, 4, 5, 6, 7, 8, 9,
   4, 5, 6, 7, 8, 9, 5, 6, 7, 8, 9, 6, 7, 8, 9, 7, 8, 9, 8, 9, 9].getD n 0

/-! ### Monomials and sparse polynomials in `u₀ … u₃` -/

/-- the monomial `u₀^e0 u₁^e1 u₂^e2 u₃^e3` -/
structure UMono where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  deriving DecidableEq, Inhabited, Repr

namespace UMono

/-- the monomial `1` -/
def one : UMono := ⟨0, 0, 0, 0⟩

/-- product of monomials -/
def mul (a b : UMono) : UMono := ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3⟩

/-- the variable `u_j` (`j ≥ 3` gives `u₃`) -/
def var : Nat → UMono
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

/-- lexicographic order (only used to sort; any order would do for soundness) -/
def le (a b : UMono) : Bool :=
  if a.e0 ≠ b.e0 then a.e0 < b.e0 else
  if a.e1 ≠ b.e1 then a.e1 < b.e1 else
  if a.e2 ≠ b.e2 then a.e2 < b.e2 else a.e3 ≤ b.e3

/-- componentwise maximum -/
def max (a b : UMono) : UMono := ⟨Nat.max a.e0 b.e0, Nat.max a.e1 b.e1, Nat.max a.e2 b.e2, Nat.max a.e3 b.e3⟩

/-- all exponents are `< r` -/
def lt (a : UMono) (r : Nat) : Bool := a.e0 < r && a.e1 < r && a.e2 < r && a.e3 < r

/-- the largest exponent -/
def maxExp (a : UMono) : Nat := Nat.max (Nat.max a.e0 a.e1) (Nat.max a.e2 a.e3)

end UMono

/-- a polynomial in `u`: a list of (monomial, coefficient); the same monomial may occur several times -/
abbrev UPoly := List (UMono × Int)

namespace UPoly

/-- merge neighbouring equal monomials and drop zero coefficients -/
def mergeAdj : List (UMono × Int) → List (UMono × Int)
  | [] => []
  | p :: rest =>
    match mergeAdj rest with
    | [] => if p.2 = 0 then [] else [p]
    | q :: rest' =>
      if p.1 = q.1 then (if p.2 + q.2 = 0 then rest' else (p.1, p.2 + q.2) :: rest')
      else if p.2 = 0 then q :: rest' else p :: q :: rest'

/-- normal form: sorted, merged -/
def norm (p : UPoly) : UPoly := mergeAdj (p.mergeSort fun a b => a.1.le b.1)

/-- the constant `c` -/
def const (c : Int) : UPoly := if c = 0 then [] else [(UMono.one, c)]

/-- sum -/
def add (p q : UPoly) : UPoly := norm (p ++ q)

/-- negation -/
def neg (p : UPoly) : UPoly := p.map fun a => (a.1, -a.2)

/-- difference -/
def sub (p q : UPoly) : UPoly := norm (p ++ neg q)

/-- multiple by an integer -/
def smul (k : Int) (p : UPoly) : UPoly := p.map fun a => (a.1, k * a.2)

/-- product, before normalisation -/
def mulRaw (p q : UPoly) : UPoly := p.flatMap fun a => q.map fun b => (a.1.mul b.1, a.2 * b.2)

/-- product -/
def mul (p q : UPoly) : UPoly := norm (mulRaw p q)

/-- sum of a list -/
def sum (l : List UPoly) : UPoly := norm l.flatten

end UPoly

open UPoly

/-! ### Planes, triple points, the quadric -/

/-- position of the symbol `s` in the chamber `order` (a permutation of `0..4`) -/
def posOf : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, s => if x = s then 0 else posOf xs s + 1

/-- coordinate `c` of `H5` is `h5Sign order c · Σ_{t ∈ h5Gaps order c} g_t`: the value of symbol `c + 1` minus the
value of symbol `0`, a signed sum of the gaps between them (`planes` of prodverify.py) -/
def h5Sign (order : List Nat) (c : Nat) : Int := if posOf order 0 < posOf order (c + 1) then 1 else -1

/-- the gaps between symbol `0` and symbol `c + 1` -/
def h5Gaps (order : List Nat) (c : Nat) : List Nat :=
  List.range' (Nat.min (posOf order 0) (posOf order (c + 1)))
    (Nat.max (posOf order 0) (posOf order (c + 1)) - Nat.min (posOf order 0) (posOf order (c + 1)))

/-- gap `t` as a linear form in `u`: `g_t = Σ_j M[t][j] u_j`, `M` stored row-major -/
def gapP (M : Array Int) (t : Nat) : UPoly := norm ((List.range 4).map fun j => (UMono.var j, M.getD (4 * t + j) 0))

/-- coordinate `c` of plane `t` -/
def planeP (order : List Nat) (M : Array Int) (t c : Nat) : UPoly :=
  if t < 4 then const (if c = t then 1 else 0)
  else if t = 4 then const 1
  else smul (h5Sign order c) (UPoly.sum ((h5Gaps order c).map (gapP M)))

/-- three products -/
def mul3 (a b c : UPoly) : UPoly := mul (mul a b) c

/-- determinant of a 3 × 3 matrix (Leibniz, the order of `det3` in prodverify.py) -/
def det3P (m : Nat → Nat → UPoly) : UPoly :=
  norm (mul3 (m 0 0) (m 1 1) (m 2 2) ++ mul3 (m 0 1) (m 1 2) (m 2 0) ++ mul3 (m 0 2) (m 1 0) (m 2 1) ++
    neg (mul3 (m 0 0) (m 1 2) (m 2 1)) ++ neg (mul3 (m 0 1) (m 1 0) (m 2 2)) ++ neg (mul3 (m 0 2) (m 1 1) (m 2 0)))

/-- column `k` of the minor without column `l` -/
def colSkip (l k : Nat) : Nat := if k < l then k else k + 1

/-- coordinate `l` of the cofactor vector of three rows `P 0, P 1, P 2`: `(-1)^l det(rows without column l)` -/
def cofP (P : Nat → Nat → UPoly) (l : Nat) : UPoly :=
  if l % 2 = 0 then det3P (fun r k => P r (colSkip l k)) else neg (det3P (fun r k => P r (colSkip l k)))

/-- three plane indices (a triple point) -/
structure Tri where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Inhabited, Repr

/-- the plane index number `r` of a triple -/
def Tri.get (t : Tri) : Nat → Nat
  | 0 => t.a
  | 1 => t.b
  | _ => t.c

/-- the triple point `X_t` (4 coordinates) -/
def XP (order : List Nat) (M : Array Int) (t : Tri) : Array UPoly :=
  Array.ofFn (n := 4) fun l => cofP (fun r c => planeP order M (t.get r) c) l.val

/-- the 10 coefficients of `Q(x, y)` as linear form in `q` -/
def qrowP (x y : Array UPoly) : Array UPoly :=
  Array.ofFn (n := 10) fun n =>
    if pairA n = pairB n then mul (x.getD (pairA n) []) (y.getD (pairA n) [])
    else add (mul (x.getD (pairA n) []) (y.getD (pairB n) [])) (mul (x.getD (pairB n) []) (y.getD (pairA n) []))

/-- the 55 coefficients of the product of two linear forms in `q` -/
def formP (A B : Array UPoly) : Array UPoly :=
  Array.ofFn (n := 55) fun n =>
    if qqA n = qqB n then mul (A.getD (qqA n) []) (B.getD (qqA n) [])
    else add (mul (A.getD (qqA n) []) (B.getD (qqB n) [])) (mul (A.getD (qqB n) []) (B.getD (qqA n) []))

/-- difference of quadratic forms -/
def vsub (A B : Array UPoly) : Array UPoly := Array.ofFn (n := 55) fun n => sub (A.getD n []) (B.getD n [])

/-- integer multiple of a vector of polynomials -/
def vsmul (k : Int) (A : Array UPoly) : Array UPoly := A.map (smul k)

/-- an integer vector as constant polynomials -/
def constVec (n : Nat) (z : Array Int) : Array UPoly := Array.ofFn (n := n) fun i => const (z.getD i.val 0)

/-! ### Terms -/

/-- the terms of a certificate (prodverify.py, class `Terms`) -/
inductive Term where
  /-- `(s1 Q(X_a1, X_b1)) (s2 Q(X_a2, X_b2))`: product of two linear rows -/
  | L (s1 : Int) (a1 b1 : Tri) (s2 : Int) (a2 b2 : Tri)
  /-- `Q(P,R)^2 - Q(P,P) Q(R,R)` -/
  | D (P R : Tri)
  /-- `Q(P,P) Q(R,R) - Q(P,R)^2` -/
  | N (P R : Tri)
  /-- nappe term: `w = 1`: `cx cp (Q(P,R) Q(X,R) - Q(R,R) Q(X,P))`, otherwise `cx cr (Q(P,R) Q(X,P) - Q(P,P) Q(X,R))` -/
  | A (w : Nat) (X : Tri) (cx : Int) (P : Tri) (cp : Int) (R : Tri) (cr : Int)
  /-- signature term `Q(X,Z)^2 - Q(X,X) Q(Z,Z)`, `Z` an integer vector (only `≥ 0` at a realization) -/
  | R (X : Tri) (z : Array Int)
  /-- square term `(z · q)^2` (only `≥ 0`) -/
  | S (z : Array Int)
  deriving Inhabited

/-- terms that are strictly positive at a realization (`R` and `S` are only non-negative) -/
def Term.strict : Term → Bool
  | .R _ _ => false
  | .S _ => false
  | _ => true

/-- `Q(P,R)^2 - Q(P,P) Q(R,R)` as a vector of 55 polynomials -/
def dP (X : Tri → Array UPoly) (P R : Tri) : Array UPoly :=
  vsub (formP (qrowP (X P) (X R)) (qrowP (X P) (X R))) (formP (qrowP (X P) (X P)) (qrowP (X R) (X R)))

/-- the 55 coefficient polynomials of a term, given the triple points -/
def termP (X : Tri → Array UPoly) : Term → Array UPoly
  | .L s1 a1 b1 s2 a2 b2 => formP (vsmul s1 (qrowP (X a1) (X b1))) (vsmul s2 (qrowP (X a2) (X b2)))
  | .D P R => dP X P R
  | .N P R => vsmul (-1) (dP X P R)
  | .A w Xt cx P cp R cr =>
    if w = 1 then
      vsmul (cx * cp) (vsub (formP (qrowP (X P) (X R)) (qrowP (X Xt) (X R))) (formP (qrowP (X R) (X R)) (qrowP (X Xt) (X P))))
    else
      vsmul (cx * cr) (vsub (formP (qrowP (X P) (X R)) (qrowP (X Xt) (X P))) (formP (qrowP (X P) (X P)) (qrowP (X Xt) (X R))))
  | .R Xt z =>
    vsub (formP (qrowP (X Xt) (constVec 4 z)) (qrowP (X Xt) (constVec 4 z)))
      (formP (qrowP (X Xt) (X Xt)) (qrowP (constVec 4 z) (constVec 4 z)))
  | .S z => formP (constVec 10 z) (constVec 10 z)

/-- the triple points of a cone, computed at most once each (`Thunk`); triples with an index `≥ 6` are computed directly -/
def xCache (order : List Nat) (M : Array Int) : Tri → Array UPoly :=
  let cache : Array (Thunk (Array UPoly)) :=
    Array.ofFn (n := 216) fun i => Thunk.mk fun _ => XP order M ⟨i.val / 36, i.val / 6 % 6, i.val % 6⟩
  fun t => if t.a < 6 ∧ t.b < 6 ∧ t.c < 6 then (cache.getD (36 * t.a + 6 * t.b + t.c) (Thunk.pure #[])).get
    else XP order M t

/-! ### The identity of a cone -/

/-- one entry `(term, μ, num/den)` of a cone certificate -/
structure Entry where
  ti : Nat
  mu : UMono
  num : Int
  den : Int
  deriving Inhabited

/-- a cone `g = M u` with its certificate -/
structure Cone where
  M : Array Int
  entries : Array Entry
  terms : Array Term
  deriving Inhabited

/-- the term of an entry -/
def Cone.term (c : Cone) (e : Entry) : Term := c.terms.getD e.ti default

/-- a quadratic form as a flat list `(q-monomial, u-monomial, coefficient)` -/
def flat (F : Array UPoly) : List (Nat × UMono × Int) :=
  (List.range 55).flatMap fun n => (F.getD n []).map fun a => (n, a.1, a.2)

/-- componentwise maximum of the exponents of a flat list -/
def flatMax (l : List (Nat × UMono × Int)) : UMono := l.foldl (fun m x => m.max x.2.1) UMono.one

/-- position of `(q-monomial n, u-monomial m)` in the dense array (exponents `< r`) -/
def idx (r n : Nat) (m : UMono) : Nat := n + 55 * (m.e0 + r * (m.e1 + r * (m.e2 + r * m.e3)))

/-- add `w u^μ F` to the dense array -/
def accum (r : Nat) (w : Int) (mu : UMono) (A : Array Int) (l : List (Nat × UMono × Int)) : Array Int :=
  l.foldl (fun A x => A.modify (idx r x.1 (x.2.1.mul mu)) (· + w * x.2.2)) A

/-- the common denominator of the coefficients of a cone -/
def Cone.lcmDen (c : Cone) : Nat := c.entries.foldl (fun l e => Nat.lcm l e.den.toNat) 1

/-- the integer weight of an entry: `num/den` times the common denominator `L` (checked to be positive) -/
def weight (L : Int) (e : Entry) : Int := e.num * (L / e.den)

/-- the term polynomials of a cone, as flat lists -/
def coneFlat (order : List Nat) (c : Cone) : Array (List (Nat × UMono × Int)) :=
  c.terms.map fun t => flat (termP (xCache order c.M) t)

/-- the radix of the dense array: larger than every exponent of `u` in the identity -/
def coneRadix (mx : Array UMono) (c : Cone) : Nat :=
  1 + c.entries.foldl (fun r e => Nat.max r ((mx.getD e.ti UMono.one).mul e.mu).maxExp) 0

/-- an entry names a term of the table, has a positive weight, and its exponents are below the radix -/
def entryOk (mx : Array UMono) (r : Nat) (L : Int) (c : Cone) (e : Entry) : Bool :=
  e.ti < c.terms.size && decide (0 < weight L e) && ((mx.getD e.ti UMono.one).mul e.mu).lt r

/-- the dense expansion of `Σ w u^μ term(q; M u)` -/
def coneArray (F : Array (List (Nat × UMono × Int))) (r : Nat) (L : Int) (c : Cone) : Array Int :=
  c.entries.foldl (fun A e => accum r (weight L e) e.mu A (F.getD e.ti [])) (Array.replicate (55 * r ^ 4) 0)

/-- the check of one cone: every entry has a positive weight and a term of the table, some term is strictly positive,
and `Σ w u^μ term(q; M u)` expands to zero -/
def checkCone (order : List Nat) (c : Cone) : Bool :=
  let F := coneFlat order c
  let mx := F.map flatMax
  let r := coneRadix mx c
  let L : Int := c.lcmDen
  c.M.size = 16 && c.entries.all (entryOk mx r L c) && c.entries.any (fun e => (c.term e).strict) &&
    (coneArray F r L c).all (· == 0)

/-! ### Cones covering the chamber: edge-bisection trees (prodverify.covered, subdiv.split) -/

/-- a bisection tree: a leaf is cone `k` of the case, a split bisects the edge `a b` -/
inductive CTree where
  | leaf (k : Nat)
  | split (a b : Nat) (l r : CTree)
  deriving Inhabited

/-- column `j` of a row-major 4 × 4 matrix -/
def col (M : Array Int) (j : Nat) : List Int := (List.range 4).map fun i => M.getD (4 * i + j) 0

/-- replace column `j` -/
def setCol (M : Array Int) (j : Nat) (v : List Int) : Array Int :=
  Array.ofFn (n := 16) fun k => if k.val % 4 = j then v.getD (k.val / 4) 0 else M.getD k.val 0

/-- gcd of a list of integers -/
def gcdList (l : List Int) : Nat := l.foldl (fun g x => Nat.gcd g x.natAbs) 0

/-- `s_b col_a + s_a col_b`, `s` the column sums -/
def midVec (M : Array Int) (a b : Nat) : List Int :=
  (List.range 4).map fun i => M.getD (4 * i + a) 0 * (col M b).sum + M.getD (4 * i + b) 0 * (col M a).sum

/-- the midpoint of the edge `a b` (subdiv.split): `(s_b col_a + s_a col_b) / gcd` -/
def midpoint (M : Array Int) (a b : Nat) : List Int :=
  (midVec M a b).map fun x => x / (gcdList (midVec M a b) : Int)

/-- the split is admissible: two distinct columns, nonnegative entries, positive column sums -/
def splitOk (M : Array Int) (a b : Nat) : Bool :=
  M.size = 16 && a < 4 && b < 4 && a ≠ b && M.all (0 ≤ ·) && decide (0 < (col M a).sum) && decide (0 < (col M b).sum)

/-- every leaf of the tree is the matrix of the cone it names; splits as subdiv.split -/
def checkTree (cones : Array Cone) : CTree → Array Int → Bool
  | .leaf k, M => k < cones.size && (cones.getD k default).M == M
  | .split a b l r, M =>
    splitOk M a b && checkTree cones l (setCol M a (midpoint M a b)) && checkTree cones r (setCol M b (midpoint M a b))

/-- the identity matrix (the chamber) -/
def I4 : Array Int := #[1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]

/-! ### Certificates -/

/-- a case of a gauge: chamber `order`, signs `tau`, bits; `kind = 1`: certified by cones (checked here),
otherwise by toric charts (not checked here) -/
structure Case where
  order : List Nat
  tau : List Int
  bits : List Int
  kind : Nat
  cones : Array Cone
  tree : CTree
  deriving Inhabited

/-- a gauge: relabelling `perm` of the circles and its certified cases -/
structure Part where
  perm : List Nat
  cases : Array Case
  deriving Inhabited

/-- a certificate file -/
structure Cert where
  id : Nat
  parts : Array Part
  deriving Inhabited

/-- `order` is a permutation of `0..4` -/
def isPerm5 (order : List Nat) : Bool := order.length = 5 && (List.range 5).all fun s => order.contains s

/-- the check of a case certified by cones -/
def checkCase (cs : Case) : Bool :=
  isPerm5 cs.order && cs.cones.all (checkCone cs.order) && checkTree cs.cones cs.tree I4

/-- the check of a certificate: every case certified by cones is checked; cases by toric charts are skipped -/
def checkCert (c : Cert) : Bool := c.parts.all fun p => p.cases.all fun cs => cs.kind != 1 || checkCase cs

/-! ### Parsing the token format of `lean/tools/export_cert_lean.py` -/

/-- the integers of a string of decimal tokens separated by other characters (`-` makes the token negative) -/
def tokenize (s : String) : Array Int := Id.run do
  let b := s.toUTF8
  let mut out : Array Int := Array.mkEmpty (b.size / 3)
  let mut cur : Nat := 0
  let mut chunk : Nat := 0
  let mut nd : Nat := 0
  let mut neg := false
  let mut inTok := false
  for i in [0:b.size] do
    let ch := b[i]!
    if ch == 45 then
      neg := true; inTok := true
    else if 48 ≤ ch && ch ≤ 57 then
      chunk := chunk * 10 + (ch - 48).toNat; nd := nd + 1; inTok := true
      if nd == 18 then
        cur := cur * 1000000000000000000 + chunk; chunk := 0; nd := 0
    else if inTok then
      let v : Nat := cur * 10 ^ nd + chunk
      out := out.push (if neg then -(v : Int) else v)
      cur := 0; chunk := 0; nd := 0; neg := false; inTok := false
  if inTok then
    let v : Nat := cur * 10 ^ nd + chunk
    out := out.push (if neg then -(v : Int) else v)
  return out

/-- parser state: the position in the token array -/
abbrev Parser := StateT Nat (Except String)

/-- the next token -/
def next (t : Array Int) : Parser Int := fun i => if h : i < t.size then .ok (t[i], i + 1) else .error "end of data"

/-- the next token, a natural number -/
def nextNat (t : Array Int) : Parser Nat := do
  let x ← next t
  if x < 0 then throw "negative number" else pure x.toNat

/-- `n` tokens -/
def nextN (t : Array Int) (n : Nat) : Parser (List Int) := do
  let mut l : Array Int := #[]
  for _ in [0:n] do l := l.push (← next t)
  return l.toList

/-- `n` natural numbers -/
def nextNatN (t : Array Int) (n : Nat) : Parser (List Nat) := do
  let mut l : Array Nat := #[]
  for _ in [0:n] do l := l.push (← nextNat t)
  return l.toList

/-- a list of items, each announced by the token `1`, closed by `0` -/
def many (t : Array Int) (item : Parser α) : Nat → Array α → Parser (Array α)
  | 0, _ => throw "out of fuel"
  | fuel + 1, acc => do
    let tag ← next t
    if tag = 0 then pure acc
    else if tag = 1 then many t item fuel (acc.push (← item))
    else throw "bad list tag"

/-- a triple -/
def triP (t : Array Int) : Parser Tri := do
  let a ← nextNat t; let b ← nextNat t; let c ← nextNat t
  pure ⟨a, b, c⟩

/-- a term -/
def termParse (t : Array Int) : Parser Term := do
  let k ← nextNat t
  match k with
  | 0 => do
    let s1 ← next t; let a1 ← triP t; let b1 ← triP t; let s2 ← next t; let a2 ← triP t; let b2 ← triP t
    pure (.L s1 a1 b1 s2 a2 b2)
  | 1 => do let P ← triP t; let R ← triP t; pure (.D P R)
  | 2 => do let P ← triP t; let R ← triP t; pure (.N P R)
  | 3 => do
    let w ← nextNat t; let X ← triP t; let cx ← next t; let P ← triP t; let cp ← next t; let R ← triP t; let cr ← next t
    if w = 1 ∨ w = 2 then pure (.A w X cx P cp R cr) else throw "bad nappe term"
  | 4 => do let X ← triP t; let z ← nextN t 4; pure (.R X z.toArray)
  | 5 => do let z ← nextN t 10; pure (.S z.toArray)
  | _ => throw "unknown term"

/-- an entry -/
def entryParse (t : Array Int) : Parser Entry := do
  let ti ← nextNat t
  let m ← nextNatN t 4
  let num ← next t; let den ← next t
  pure ⟨ti, ⟨m.getD 0 0, m.getD 1 0, m.getD 2 0, m.getD 3 0⟩, num, den⟩

/-- a cone -/
def coneParse (t : Array Int) : Parser Cone := do
  let M ← nextN t 16
  let es ← many t (entryParse t) t.size #[]
  let ts ← many t (termParse t) t.size #[]
  pure ⟨M.toArray, es, ts⟩

/-- a bisection tree -/
def treeParse (t : Array Int) : Nat → Parser CTree
  | 0 => throw "tree too deep"
  | fuel + 1 => do
    let k ← nextNat t
    if k = 1 then return .leaf (← nextNat t)
    else if k = 2 then
      let a ← nextNat t; let b ← nextNat t
      let l ← treeParse t fuel; let r ← treeParse t fuel
      return .split a b l r
    else throw "bad tree"

/-- a case -/
def caseParse (t : Array Int) : Parser Case := do
  let order ← nextNatN t 5
  let tau ← nextN t 6
  let nb ← nextNat t
  let bits ← nextN t nb
  let kind ← nextNat t
  if kind = 1 then
    let cones ← many t (coneParse t) t.size #[]
    let tree ← treeParse t 64
    pure ⟨order, tau, bits, 1, cones, tree⟩
  else pure ⟨order, tau, bits, kind, #[], .leaf 0⟩

/-- a gauge -/
def partParse (t : Array Int) : Parser Part := do
  let perm ← nextNatN t 6
  let cases ← many t (caseParse t) t.size #[]
  pure ⟨perm, cases⟩

/-- the format tag of `lean/tools/export_cert_lean.py` -/
def formatTag : Int := 20251215

/-- a certificate -/
def certParse (t : Array Int) : Parser Cert := do
  let tag ← next t
  if tag ≠ formatTag then throw "bad format tag"
  let id ← nextNat t
  let parts ← many t (partParse t) t.size #[]
  if (← get) ≠ t.size then throw "trailing data"
  pure ⟨id, parts⟩

/-- the certificate encoded by a string -/
def parse (s : String) : Option Cert :=
  match certParse (tokenize s) 0 with
  | .ok (c, _) => some c
  | .error _ => none

/-- the check of the certificate encoded by a string -/
def checkStr (s : String) : Bool :=
  match parse s with
  | some c => checkCert c
  | none => false

/-- id, number of gauges, cases, cases by cones, cones, entries -/
def summary (c : Cert) : List Nat :=
  let cases := c.parts.toList.flatMap fun p => p.cases.toList
  [c.id, c.parts.size, cases.length, (cases.filter fun cs => cs.kind = 1).length,
    (cases.map fun cs => cs.cones.size).sum, (cases.map fun cs => (cs.cones.toList.map fun c => c.entries.size).sum).sum]

/-- the summary of the certificate encoded by a string -/
def summaryStr (s : String) : List Nat :=
  match parse s with
  | some c => summary c
  | none => []

end ProdCert
