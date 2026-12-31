import ProdCheck.Check

/-!
# Box certificates in toric charts of the chamber: the executable checker

A case may be certified, instead of by cones, by boxes in charts (`boxes_refute` of prodverify.py).  The terms are
polynomials in the gaps `g = u` (the cone `M = I4`).  A chart is a rooted tree on the four gaps (`par`, root `-1`); on
the part of the chamber where every gap is below its parent, `x_a = g_a / g_par(a)` for the three non-root gaps, and
`g_a = Π_j x_j^(E a j)` (the product over the path from `a` up to the root, `g_root = 1`).  A box of a chart is
`x_j = (a_j + b_j y_j) / d_j`, `0 < y_j < 1`, and its certificate is a list of entries `(term, β, k, c)`, `c > 0`,
`0 ≤ β ≤ k`, with the identity
    `Σ c y^β (1 - y)^(k - β) G_term(q, y) = 0`   identically in `(q, y)`,
where `G_term = Π_j d_j^(deg_j) · x^(-low) · term(q; g(x))` (the term divided by the largest monomial of `x` dividing it).

Here: the term polynomials in `u` (`termP`, as for cones), their substitution `g = x^E`, the division by `x^low`, the
substitution `x = (a + b y) / d` (all as sparse polynomials), the multipliers grouped by term, and the expansion of the
identity in the dense array of the cone checker (variables `y₀ y₁ y₂` in place of `u₀ u₁ u₂`).
-/

namespace ProdCert

open UPoly

/-! ### Charts -/

/-- the exponent matrix of a chart: `E a j = 1` if the non-root gap number `j` (in increasing order) lies on the path from
the gap `a` up to the root (root excluded); `none` if `par` is not a rooted tree on `0..3` -/
def chartE (par : Array Int) : Option (Array (Array Nat)) :=
  if par.size ≠ 4 then none else
  match (List.range 4).filter (fun a => par.getD a 0 = -1) with
  | [root] =>
    let nodes := (List.range 4).filter (· ≠ root)
    -- the path from `a` to the root (at most 4 steps; longer means a cycle or a bad parent)
    let path (a : Nat) : Option (List Nat) := Id.run do
      let mut b := a
      let mut p : List Nat := []
      for _ in [0:5] do
        if b = root then return some p
        if b ≥ 4 ∨ p.contains b then return none
        p := b :: p
        let nb := par.getD b (-1)
        if nb < 0 then return none
        b := nb.toNat
      return none
    let rows := (List.range 4).map fun a => (path a).map fun p => (nodes.map fun n => if p.contains n then 1 else 0).toArray
    if rows.all Option.isSome then some (rows.map fun r => r.getD #[]).toArray else none
  | _ => none

/-- the 24 orders of the four gaps -/
def perms4 : List (List Nat) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
   [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

/-- every strict order of the four gaps has, in some chart, every non-root gap below its parent (`charts_cover`);
`perm` lists the gaps in increasing order, the rank of a gap is its position in `perm` -/
def chartsCover (pars : List (Array Int)) : Bool :=
  perms4.all fun perm =>
    pars.any fun par => (List.range 4).all fun a =>
      par.getD a 0 = -1 || decide (posOf perm a < posOf perm (par.getD a 0).toNat)

/-- the parent array has four entries, exactly one `-1` (the root), the others in `0..3` -/
def parOk (par : Array Int) : Bool :=
  par.size = 4 && ((List.range 4).filter fun a => par.getD a 0 = -1).length = 1 &&
    (List.range 4).all fun a => par.getD a 0 = -1 || (decide (0 ≤ par.getD a 0) && decide (par.getD a 0 < 4))

/-- the root of a chart -/
def chartRoot (par : Array Int) : Nat := ((List.range 4).filter fun a => par.getD a 0 = -1).headD 0

/-- the non-root gaps in increasing order: the chart coordinates are `x_j = g_(n_j) / g_(par n_j)` -/
def chartNodes (par : Array Int) : List Nat := (List.range 4).filter fun a => par.getD a 0 ≠ -1

/-- the parent of the non-root gap number `j` -/
def chartParent (par : Array Int) (j : Nat) : Nat := (par.getD ((chartNodes par).getD j 0) 0).toNat

/-- `k`-th power of a monomial -/
def UMono.pow (m : UMono) (k : Nat) : UMono := ⟨k * m.e0, k * m.e1, k * m.e2, k * m.e3⟩

/-- the exponent matrix telescopes: for every gap `a`,
`Π_j g_(n_j)^(E a j) · g_root = g_a · Π_j g_(par n_j)^(E a j)` (as monomials in the gaps), so that at
`x_j = g_(n_j) / g_(par n_j)` the gaps of the chart point are `g_a / g_root` -/
def telescopeOk (par : Array Int) (E : Array (Array Nat)) : Bool :=
  (chartNodes par).length = 3 && (List.range 4).all fun a =>
    let row := E.getD a #[]
    let num := (((UMono.var ((chartNodes par).getD 0 0)).pow (row.getD 0 0)).mul
      ((UMono.var ((chartNodes par).getD 1 0)).pow (row.getD 1 0))).mul
      ((UMono.var ((chartNodes par).getD 2 0)).pow (row.getD 2 0))
    let den := (((UMono.var (chartParent par 0)).pow (row.getD 0 0)).mul
      ((UMono.var (chartParent par 1)).pow (row.getD 1 0))).mul ((UMono.var (chartParent par 2)).pow (row.getD 2 0))
    decide (num.mul (UMono.var (chartRoot par)) = (UMono.var a).mul den)

/-! ### Boxes -/

/-- an entry `(term, β, k, num/den)` of a box certificate: the multiplier `y^β (1 - y)^(k - β)` -/
structure BEntry where
  ti : Nat
  beta : UMono
  k : UMono
  num : Int
  den : Int
  deriving Inhabited

/-- a box `x_j = (a_j + b_j y_j) / d_j` of a chart with its certificate -/
structure Box where
  a : Array Int
  b : Array Int
  d : Array Int
  entries : Array BEntry
  terms : Array Term
  deriving Inhabited

/-- the term of an entry -/
def Box.term (bx : Box) (e : BEntry) : Term := bx.terms.getD e.ti default

/-- a chart with its boxes -/
structure Chart where
  par : Array Int
  boxes : Array Box
  deriving Inhabited

/-- the x-exponents of the gap monomial `u^κ` under `g = x^E` -/
def chartExp (E : Array (Array Nat)) (m : UMono) : UMono :=
  let col (j : Nat) : Nat := m.e0 * (E.getD 0 #[]).getD j 0 + m.e1 * (E.getD 1 #[]).getD j 0 +
    m.e2 * (E.getD 2 #[]).getD j 0 + m.e3 * (E.getD 3 #[]).getD j 0
  ⟨col 0, col 1, col 2, 0⟩

/-- componentwise minimum of the exponents of a flat list (`m0` if empty) -/
def flatMin (l : List (Nat × UMono × Int)) (m0 : UMono) : UMono :=
  l.foldl (fun m x => ⟨Nat.min m.e0 x.2.1.e0, Nat.min m.e1 x.2.1.e1, Nat.min m.e2 x.2.1.e2, Nat.min m.e3 x.2.1.e3⟩) m0

/-- exponent difference (`a - b`, truncated) -/
def UMono.sub (a b : UMono) : UMono := ⟨a.e0 - b.e0, a.e1 - b.e1, a.e2 - b.e2, a.e3 - b.e3⟩

/-- a term in the chart coordinates `x` (flat list, exponents of `x₀ x₁ x₂` in the first three places) -/
def chartFlat (E : Array (Array Nat)) (F : Array UPoly) : List (Nat × UMono × Int) :=
  (flat F).map fun x => (x.1, chartExp E x.2.1, x.2.2)

/-- the same divided by the largest monomial of `x` dividing it -/
def divLow (l : List (Nat × UMono × Int)) : List (Nat × UMono × Int) :=
  let low := flatMin l (flatMax l)
  l.map fun x => (x.1, x.2.1.sub low, x.2.2)

/-- `a + b y_j` -/
def affP (j : Nat) (a b : Int) : UPoly := norm [(UMono.one, a), (UMono.var j, b)]

/-- `p^e` -/
def powP (p : UPoly) : Nat → UPoly
  | 0 => const 1
  | e + 1 => mul (powP p e) p

/-- `(a_j + b_j y_j)^e d_j^(deg - e)`, i.e. `d_j^deg x_j^e` -/
def affPow (j : Nat) (a b d : Int) (deg e : Nat) : UPoly := smul (d ^ (deg - e)) (powP (affP j a b) e)

/-- the term polynomial in `y`: `x^e ↦ Π_j d_j^(deg_j) x_j^(e_j)`, coefficients of `q_i q_j` in 55 places -/
def boxG (bx : Box) (deg : UMono) (l : List (Nat × UMono × Int)) : Array UPoly :=
  let pw (j : Nat) (dg : Nat) : Array UPoly :=
    Array.ofFn (n := dg + 1) fun e => affPow j (bx.a.getD j 0) (bx.b.getD j 0) (bx.d.getD j 1) dg e.val
  let P0 := pw 0 deg.e0
  let P1 := pw 1 deg.e1
  let P2 := pw 2 deg.e2
  let raw : Array UPoly := l.foldl (fun A x => A.modify x.1 fun p =>
      smul x.2.2 (mul3 (P0.getD x.2.1.e0 []) (P1.getD x.2.1.e1 []) (P2.getD x.2.1.e2 [])) ++ p)
    (Array.replicate 55 [])
  raw.map norm

/-- the Bernstein multiplier `y^β (1 - y)^(k - β)` -/
def bernP (beta k : UMono) : UPoly :=
  mul [(beta, 1)] (mul3 (powP (affP 0 1 (-1)) (k.e0 - beta.e0)) (powP (affP 1 1 (-1)) (k.e1 - beta.e1))
    (powP (affP 2 1 (-1)) (k.e2 - beta.e2)))

/-- the common denominator of the coefficients of a box -/
def Box.lcmDen (bx : Box) : Nat := bx.entries.foldl (fun l e => Nat.lcm l e.den.toNat) 1

/-- the weight of an entry -/
def bweight (L : Int) (e : BEntry) : Int := e.num * (L / e.den)

/-- the multipliers of the box summed per term: `P_t = Σ_{entries of t} w y^β (1 - y)^(k - β)` -/
def boxP (bx : Box) (L : Int) : Array UPoly :=
  (bx.entries.foldl (fun Ps e => Ps.modify e.ti fun p => smul (bweight L e) (bernP e.beta e.k) ++ p)
    (Array.replicate bx.terms.size [])).map norm

/-- the dense expansion of `Σ_t P_t G_t` -/
def boxArray (Ps : Array UPoly) (G : Array (List (Nat × UMono × Int))) (r : Nat) : Array Int :=
  (List.range Ps.size).foldl (fun A t => (Ps.getD t []).foldl (fun A m => accum r m.2 m.1 A (G.getD t [])) A)
    (Array.replicate (55 * r ^ 4) 0)

/-- the exponents of every product `P_t G_t` are below the radix -/
def boxBounds (Ps : Array UPoly) (G : Array (List (Nat × UMono × Int))) (r : Nat) : Bool :=
  (List.range Ps.size).all fun t => (Ps.getD t []).all fun m => ((flatMax (G.getD t [])).mul m.1).lt r

/-- an entry names a term of the table and has a positive weight and `β ≤ k` -/
def bentryOk (bx : Box) (L : Int) (e : BEntry) : Bool :=
  e.ti < bx.terms.size && decide (0 < bweight L e) && e.beta.e0 ≤ e.k.e0 && e.beta.e1 ≤ e.k.e1 && e.beta.e2 ≤ e.k.e2

/-- the terms of a box in the chart coordinates, divided by the largest monomial of `x` dividing them -/
def boxFX (order : List Nat) (E : Array (Array Nat)) (bx : Box) : Array (List (Nat × UMono × Int)) :=
  bx.terms.map fun t => divLow (chartFlat E (termP (xCache order I4) t))

/-- the degree bound of the terms of a box on each axis -/
def boxDeg (FX : Array (List (Nat × UMono × Int))) : UMono := FX.foldl (fun m l => m.max (flatMax l)) UMono.one

/-- the terms of a box as polynomials in `y` (flat lists) -/
def boxGs (bx : Box) (deg : UMono) (FX : Array (List (Nat × UMono × Int))) : Array (List (Nat × UMono × Int)) :=
  FX.map fun l => flat (boxG bx deg l)

/-- the radix of the dense array of a box -/
def boxRadix (bx : Box) (deg : UMono) : Nat := 1 + deg.maxExp + bx.entries.foldl (fun r e => Nat.max r e.k.maxExp) 0

/-- the check of a box of the chart with exponent matrix `E` -/
def checkBox (order : List Nat) (E : Array (Array Nat)) (bx : Box) : Bool :=
  let FX := boxFX order E bx
  let deg := boxDeg FX
  let G := boxGs bx deg FX
  let L : Int := bx.lcmDen
  let Ps := boxP bx L
  let r := boxRadix bx deg
  bx.a.size = 3 && bx.b.size = 3 && bx.d.size = 3 && bx.a.all (0 ≤ ·) && bx.b.all (0 < ·) && bx.d.all (0 < ·) &&
    bx.entries.all (bentryOk bx L) && bx.entries.any (fun e => (bx.term e).strict) && boxBounds Ps G r &&
    (boxArray Ps G r).all (· == 0)


/-! ### The boxes of a chart cover the unit cube -/

/-- the lower corner coordinate `a_j / d_j` of a box, as (numerator, denominator) -/
def Box.loQ (bx : Box) (j : Nat) : Int × Int := (bx.a.getD j 0, bx.d.getD j 1)

/-- the upper corner coordinate `(a_j + b_j) / d_j` -/
def Box.hiQ (bx : Box) (j : Nat) : Int × Int := (bx.a.getD j 0 + bx.b.getD j 0, bx.d.getD j 1)

/-- `p ≤ p'` for fractions with positive denominators -/
def qle (p p' : Int × Int) : Bool := p.1 * p'.2 ≤ p'.1 * p.2

/-- drop neighbouring equal fractions -/
def dedupQ : List (Int × Int) → List (Int × Int)
  | a :: b :: rest => if qle a b && qle b a then dedupQ (b :: rest) else a :: dedupQ (b :: rest)
  | l => l

/-- the grid of axis `j`: `0`, `1` and the corner coordinates of all boxes, sorted -/
def gridQ (boxes : Array Box) (j : Nat) : List (Int × Int) :=
  dedupQ ((([(0, 1), (1, 1)] ++ boxes.toList.flatMap fun (bx : Box) => [bx.loQ j, bx.hiQ j])).mergeSort qle)

/-- consecutive pairs of a list (the cells of a grid) -/
def cellsQ : List (Int × Int) → List ((Int × Int) × (Int × Int))
  | a :: b :: rest => (a, b) :: cellsQ (b :: rest)
  | _ => []

/-- a grid starts at or below `0`, ends at or above `1`, has positive denominators and at least two points -/
def gridOk : List (Int × Int) → Bool
  | a :: b :: rest => (a :: b :: rest).all (fun p => decide (0 < p.2)) && qle a (0, 1) &&
      qle (1, 1) ((b :: rest).getLast (by simp))
  | _ => false

/-- every cell of the product grid lies in a box of the chart: the closed boxes cover the unit cube
(implied by prodverify.tiles: boxes in the cube, disjoint interiors, total volume 1) -/
def coversCube (boxes : Array Box) : Bool :=
  gridOk (gridQ boxes 0) && gridOk (gridQ boxes 1) && gridOk (gridQ boxes 2) &&
    boxes.all (fun bx => bx.d.size = 3 && bx.d.all (0 < ·)) &&
    (cellsQ (gridQ boxes 0)).all fun c0 => (cellsQ (gridQ boxes 1)).all fun c1 => (cellsQ (gridQ boxes 2)).all fun c2 =>
      boxes.any fun bx => qle (bx.loQ 0) c0.1 && qle c0.2 (bx.hiQ 0) && qle (bx.loQ 1) c1.1 && qle c1.2 (bx.hiQ 1) &&
        qle (bx.loQ 2) c2.1 && qle c2.2 (bx.hiQ 2)

/-! ### Certificates by charts -/

/-- a case certified by boxes in charts; `status = 1`: every box has a plain identity (checked here), otherwise some box
carries a certificate of another kind (slack, frames: not checked here) -/
structure BCase where
  order : List Nat
  tau : List Int
  bits : List Int
  status : Nat
  charts : Array Chart
  deriving Inhabited

/-- a gauge with its cases by charts -/
structure BPart where
  perm : List Nat
  cases : Array BCase
  deriving Inhabited

/-- the cases by charts of a certificate file -/
structure BCert where
  id : Nat
  parts : Array BPart
  deriving Inhabited

/-- the check of a case by charts: every chart is a rooted tree, the charts cover the chamber, the boxes of every chart
cover the unit cube, every box is checked -/
def checkBCase (cs : BCase) : Bool :=
  isPerm5 cs.order && chartsCover (cs.charts.toList.map (·.par)) &&
    cs.charts.all fun ch => parOk ch.par && coversCube ch.boxes && match chartE ch.par with
      | some E => telescopeOk ch.par E && ch.boxes.all (checkBox cs.order E)
      | none => false

/-- the check of all cases by charts with plain identities (`status = 1`) -/
def checkBCert (c : BCert) : Bool := c.parts.all fun p => p.cases.all fun cs => cs.status != 1 || checkBCase cs

/-! ### Parsing (token format `lean/tools/export_cert_lean.py`, boxes) -/

/-- a box entry -/
def bentryParse (t : Array Int) : Parser BEntry := do
  let ti ← nextNat t
  let b ← nextNatN t 3
  let k ← nextNatN t 3
  let num ← next t; let den ← next t
  pure ⟨ti, ⟨b.getD 0 0, b.getD 1 0, b.getD 2 0, 0⟩, ⟨k.getD 0 0, k.getD 1 0, k.getD 2 0, 0⟩, num, den⟩

/-- a box: `a[3] b[3] d[3]`, entries, terms -/
def boxParse (t : Array Int) : Parser Box := do
  let a ← nextN t 3; let b ← nextN t 3; let d ← nextN t 3
  let es ← many t (bentryParse t) t.size #[]
  let ts ← many t (termParse t) t.size #[]
  pure ⟨a.toArray, b.toArray, d.toArray, es, ts⟩

/-- a chart -/
def chartParse (t : Array Int) : Parser Chart := do
  let par ← nextN t 4
  let boxes ← many t (boxParse t) t.size #[]
  pure ⟨par.toArray, boxes⟩

/-- a case by charts -/
def bcaseParse (t : Array Int) : Parser BCase := do
  let order ← nextNatN t 5
  let tau ← nextN t 6
  let nb ← nextNat t
  let bits ← nextN t nb
  let status ← nextNat t
  if status = 1 then
    let charts ← many t (chartParse t) t.size #[]
    pure ⟨order, tau, bits, 1, charts⟩
  else pure ⟨order, tau, bits, status, #[]⟩

/-- a gauge -/
def bpartParse (t : Array Int) : Parser BPart := do
  let perm ← nextNatN t 6
  let cases ← many t (bcaseParse t) t.size #[]
  pure ⟨perm, cases⟩

/-- the format tag of the box data -/
def bformatTag : Int := 20251216

/-- the cases by charts of a certificate -/
def bcertParse (t : Array Int) : Parser BCert := do
  let tag ← next t
  if tag ≠ bformatTag then throw "bad format tag"
  let id ← nextNat t
  let parts ← many t (bpartParse t) t.size #[]
  if (← get) ≠ t.size then throw "trailing data"
  pure ⟨id, parts⟩

/-- the box data encoded by a string -/
def bparse (s : String) : Option BCert :=
  match bcertParse (tokenize s) 0 with
  | .ok (c, _) => some c
  | .error _ => none

/-- the check of the box data encoded by a string -/
def checkBStr (s : String) : Bool :=
  match bparse s with
  | some c => checkBCert c
  | none => false

/-- id, gauges, cases by charts, cases checked (status 1), charts, boxes, entries -/
def bsummary (c : BCert) : List Nat :=
  let cases := c.parts.toList.flatMap fun p => p.cases.toList
  let charts := cases.flatMap fun cs => cs.charts.toList
  let boxes := charts.flatMap fun ch => ch.boxes.toList
  [c.id, c.parts.size, cases.length, (cases.filter fun cs => cs.status = 1).length, charts.length, boxes.length,
    (boxes.map fun bx => bx.entries.size).sum]

/-- the summary of the box data encoded by a string -/
def bsummaryStr (s : String) : List Nat :=
  match bparse s with
  | some c => bsummary c
  | none => []

end ProdCert
