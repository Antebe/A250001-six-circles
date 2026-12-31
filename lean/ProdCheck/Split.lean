import ProdCheck.Box

/-!
# Tree certificates of chart boxes (split, cut, flip): the executable checker

A box of a toric chart (`ProdCheck.Box`) may be certified, instead of by one identity, by a tree (`tree_refute` and
`flip_refute` of prodverify.py) that subdivides the region of the box in new coordinates `w`:

* `{'split': [a, b], 'children': [n0, n1]}` (region with `lo_a = lo_b = 0`, `hi_a = hi_b`): where `w_a ≤ w_b`, the
  coordinates `v` with `w_a = v_a v_b`, `w_b = v_b` on the region with `hi_a` replaced by `1` (child `n0`), and the
  same with `a`, `b` exchanged (child `n1`);
* `{'cut': [a, c], 'children': [n0, n1]}` (`lo_a < c < hi_a`): the parts `w_a ≤ c` and `w_a ≥ c`;
* `{'boxes': [...]}`: boxes tiling the region, each with a plain identity;
* `{'flip': b, 'children': [n0]}` (`hi_b ≤ 1`, `lo ≥ 0`): the coordinates `v` with `w_b = 1 - v_b` on the reflected
  region `[1 - hi_b, 1 - lo_b]`.

Above the first `flip` the coordinates are a monomial chart: the gaps are `g = w^M` with an exponent matrix `M`
(4 × 3), and a split replaces `M` by `M S` (column `l` plus column `s`); the boxes are checked by `checkBox` of
`ProdCheck.Box` with the matrix `M`.  Below a `flip` the old coordinates are three polynomials `x = X(w)` with integer
coefficients (`g = x^E`, `E` the matrix at the flip); a box term is written in `x`, divided by its largest monomial of
`x`, `x = X(w)` is substituted, and the result is divided by its largest monomial of `w` (prodverify `_pbox_fast` with
`PolyChart(X, (0, 1, 2), E)`); then the identity is checked as for a box of a monomial chart.

Not supported (prodverify knows them; such cases are not exported): the nodes `hsplit` and `pchart`, divisor terms
`H`, boxes with a slack (`psd`, `frame`, `lift`), sector and corner-split certificates of chart boxes.
-/

namespace ProdCert

open UPoly

/-! ### Regions: three coordinates, corners as fractions (numerator, positive denominator) -/

/-- the fraction `0` -/
def qzero : Int × Int := (0, 1)

/-- the fraction `1` -/
def qone : Int × Int := (1, 1)

/-- `p < p'` for fractions with positive denominators -/
def qlt (p p' : Int × Int) : Bool := p.1 * p'.2 < p'.1 * p.2

/-- `1 - p` -/
def qcompl (p : Int × Int) : Int × Int := (p.2 - p.1, p.2)

/-- coordinate `j` of a corner of a region (`0` beyond the stored coordinates) -/
def rget (r : Array (Int × Int)) (j : Nat) : Int × Int := r.getD j qzero

/-- the corner `r` with coordinate `j` replaced by `p` -/
def rset (r : Array (Int × Int)) (j : Nat) (p : Int × Int) : Array (Int × Int) :=
  Array.ofFn (n := 3) fun i => if i.val = j then p else rget r i.val

/-- the corners of a region have positive denominators -/
def regOk (lo hi : Array (Int × Int)) : Bool :=
  (List.range 3).all fun j => decide (0 < (rget lo j).2) && decide (0 < (rget hi j).2)

/-- the lower corner of a region is `≥ 0` -/
def regNonneg (lo : Array (Int × Int)) : Bool := (List.range 3).all fun j => qle qzero (rget lo j)

/-- the region of a box `x_j = (a_j + b_j y_j) / d_j`: lower corner -/
def boxLo (bx : Box) : Array (Int × Int) := Array.ofFn (n := 3) fun j => bx.loQ j.val

/-- the region of a box: upper corner -/
def boxHi (bx : Box) : Array (Int × Int) := Array.ofFn (n := 3) fun j => bx.hiQ j.val

/-- the split `[a, b]` of a region: two distinct axes, both starting at `0`, with the same upper end -/
def regSplitOk (lo hi : Array (Int × Int)) (a b : Nat) : Bool :=
  a < 3 && b < 3 && a != b && (rget lo a).1 == 0 && (rget lo b).1 == 0 && qle (rget hi a) (rget hi b) &&
    qle (rget hi b) (rget hi a)

/-- the cut of axis `a` at `c`: strictly inside the region -/
def regCutOk (lo hi : Array (Int × Int)) (a : Nat) (c : Int × Int) : Bool :=
  a < 3 && decide (0 < c.2) && qlt (rget lo a) c && qlt c (rget hi a)

/-- the reflection of axis `b`: the region lies in `[0, ∞)³` and `hi_b ≤ 1` -/
def regFlipOk (lo hi : Array (Int × Int)) (b : Nat) : Bool := b < 3 && qle (rget hi b) qone && regNonneg lo

/-! ### Boxes covering a region (as `coversCube` for the unit cube) -/

/-- the grid of axis `j`: the ends `lo`, `hi` of the region and the corner coordinates of all boxes, sorted -/
def gridR (boxes : Array Box) (lo hi : Int × Int) (j : Nat) : List (Int × Int) :=
  dedupQ ((([lo, hi] ++ boxes.toList.flatMap fun (bx : Box) => [bx.loQ j, bx.hiQ j])).mergeSort qle)

/-- a grid starts at or below `lo`, ends at or above `hi`, has positive denominators and at least two points -/
def gridROk (lo hi : Int × Int) : List (Int × Int) → Bool
  | a :: b :: rest => (a :: b :: rest).all (fun p => decide (0 < p.2)) && qle a lo &&
      qle hi ((b :: rest).getLast (by simp))
  | _ => false

/-- every cell of the product grid lies in a box: the closed boxes cover the region `[lo, hi]`
(implied by prodverify.tiles_region: boxes in the region, disjoint interiors, total volume that of the region) -/
def coversRegion (boxes : Array Box) (lo hi : Array (Int × Int)) : Bool :=
  regOk lo hi && gridROk (rget lo 0) (rget hi 0) (gridR boxes (rget lo 0) (rget hi 0) 0) &&
    gridROk (rget lo 1) (rget hi 1) (gridR boxes (rget lo 1) (rget hi 1) 1) &&
    gridROk (rget lo 2) (rget hi 2) (gridR boxes (rget lo 2) (rget hi 2) 2) &&
    boxes.all (fun bx => bx.d.size = 3 && bx.d.all (0 < ·)) &&
    (cellsQ (gridR boxes (rget lo 0) (rget hi 0) 0)).all fun c0 =>
      (cellsQ (gridR boxes (rget lo 1) (rget hi 1) 1)).all fun c1 =>
      (cellsQ (gridR boxes (rget lo 2) (rget hi 2) 2)).all fun c2 =>
        boxes.any fun bx => qle (bx.loQ 0) c0.1 && qle c0.2 (bx.hiQ 0) && qle (bx.loQ 1) c1.1 && qle c1.2 (bx.hiQ 1) &&
          qle (bx.loQ 2) c2.1 && qle c2.2 (bx.hiQ 2)

/-! ### Monomial charts: the exponent matrix after a split -/

/-- the gaps `g = x^M` in the coordinates `w` with `x_s = w_s w_l` (other coordinates kept): `g = w^(M S)`, i.e.
column `l` of `M` plus column `s` (`M` 4 × 3) -/
def splitM (M : Array (Array Nat)) (s l : Nat) : Array (Array Nat) :=
  Array.ofFn (n := 4) fun a => Array.ofFn (n := 3) fun j =>
    (M.getD a.val #[]).getD j.val 0 + if j.val = l then (M.getD a.val #[]).getD s 0 else 0

/-! ### Polynomial charts: the old coordinates `x = X(w)` as three polynomials in `w` (`UPoly`, exponent `e3 = 0`) -/

/-- the variable `w_j` -/
def varP (j : Nat) : UPoly := [(UMono.var j, 1)]

/-- `p(Y(w))`: the polynomial `p` in three variables at the three polynomials `Y` -/
def compP (p : UPoly) (Y : Array UPoly) : UPoly :=
  norm (p.flatMap fun m => smul m.2 (mul3 (powP (Y.getD 0 []) m.1.e0) (powP (Y.getD 1 []) m.1.e1)
    (powP (Y.getD 2 []) m.1.e2)))

/-- `X ∘ Y` -/
def composeX (X Y : Array UPoly) : Array UPoly := Array.ofFn (n := 3) fun j => compP (X.getD j.val []) Y

/-- the reflection `w_b ↦ 1 - w_b` -/
def flipY (b : Nat) : Array UPoly :=
  Array.ofFn (n := 3) fun j => if j.val = b then [(UMono.one, 1), (UMono.var b, -1)] else varP j.val

/-- the split substitution `w_s ↦ w_s w_l` -/
def splitY (s l : Nat) : Array UPoly :=
  Array.ofFn (n := 3) fun j => if j.val = s then [((UMono.var s).mul (UMono.var l), 1)] else varP j.val

/-- the terms in `x` (flat lists) at `x = X(w)`, as 55 polynomials in `w`: `x^e ↦ X₀^e₀ X₁^e₁ X₂^e₂`
(powers up to `deg`) -/
def substG (X : Array UPoly) (deg : UMono) (l : List (Nat × UMono × Int)) : Array UPoly :=
  let pw (j : Nat) (dg : Nat) : Array UPoly := Array.ofFn (n := dg + 1) fun e => powP (X.getD j []) e.val
  let P0 := pw 0 deg.e0
  let P1 := pw 1 deg.e1
  let P2 := pw 2 deg.e2
  let raw : Array UPoly := l.foldl (fun A x => A.modify x.1 fun p =>
      smul x.2.2 (mul3 (P0.getD x.2.1.e0 []) (P1.getD x.2.1.e1 []) (P2.getD x.2.1.e2 [])) ++ p)
    (Array.replicate 55 [])
  raw.map norm

/-- the same as a flat list -/
def substX (X : Array UPoly) (l : List (Nat × UMono × Int)) : List (Nat × UMono × Int) := flat (substG X (flatMax l) l)

/-- the terms of a box of the polynomial chart `x = X(w)`, gaps `g = x^E`: in `x`, divided by the largest monomial of
`x`, `x = X(w)` substituted, divided by the largest monomial of `w` -/
def pboxFX (order : List Nat) (E : Array (Array Nat)) (X : Array UPoly) (bx : Box) : Array (List (Nat × UMono × Int)) :=
  bx.terms.map fun t => divLow (substX X (divLow (chartFlat E (termP (xCache order I4) t))))

/-! ### The identity of a box, given its terms in the box coordinates (the second half of `checkBox`) -/

/-- the checks of `checkBox` for the terms `FX` of a box, written in the coordinates of the box region -/
def checkBoxF (FX : Array (List (Nat × UMono × Int))) (bx : Box) : Bool :=
  let deg := boxDeg FX
  let G := boxGs bx deg FX
  let L : Int := bx.lcmDen
  let Ps := boxP bx L
  let r := boxRadix bx deg
  bx.a.size = 3 && bx.b.size = 3 && bx.d.size = 3 && bx.a.all (0 ≤ ·) && bx.b.all (0 < ·) && bx.d.all (0 < ·) &&
    bx.entries.all (bentryOk bx L) && bx.entries.any (fun e => (bx.term e).strict) && boxBounds Ps G r &&
    (boxArray Ps G r).all (· == 0)

/-- the check of a box of the polynomial chart `x = X(w)` with gaps `g = x^E` -/
def checkPBox (order : List Nat) (E : Array (Array Nat)) (X : Array UPoly) (bx : Box) : Bool :=
  checkBoxF (pboxFX order E X bx) bx

/-! ### Trees -/

/-- a node of a tree certificate (prodverify `tree_refute`, `flip_refute`) -/
inductive SNode where
  /-- `{'split': [a, b]}`: where `w_a ≤ w_b` the first child (`w_a = v_a v_b`, `w_b = v_b`), else the second -/
  | split (a b : Nat) (n0 n1 : SNode)
  /-- `{'cut': [a, c]}`: `w_a ≤ c` in the first child, `w_a ≥ c` in the second -/
  | cut (a : Nat) (c : Int × Int) (n0 n1 : SNode)
  /-- `{'boxes': [...]}`: boxes tiling the region, each with a plain identity -/
  | boxes (bs : Array Box)
  /-- `{'flip': b}`: the child in the coordinates `v` with `w_b = 1 - v_b` -/
  | flip (b : Nat) (n : SNode)

instance : Inhabited SNode := ⟨.boxes #[]⟩

/-- the boxes of the leaves of a tree -/
def SNode.leaves : SNode → List Box
  | .split _ _ n0 n1 => n0.leaves ++ n1.leaves
  | .cut _ _ n0 n1 => n0.leaves ++ n1.leaves
  | .boxes bs => bs.toList
  | .flip _ n => n.leaves

/-- the number of nodes of a tree -/
def SNode.size : SNode → Nat
  | .split _ _ n0 n1 => n0.size + n1.size + 1
  | .cut _ _ n0 n1 => n0.size + n1.size + 1
  | .boxes _ => 1
  | .flip _ n => n.size + 1

/-- the check of a tree below a `flip`: the region `[lo, hi]` of the coordinates `w`, old coordinates `x = X(w)`,
gaps `g = x^E` -/
def checkPNode (order : List Nat) (E : Array (Array Nat)) : SNode → Array UPoly → Array (Int × Int) → Array (Int × Int) → Bool
  | .split a b n0 n1, X, lo, hi =>
    regOk lo hi && regNonneg lo && regSplitOk lo hi a b &&
      checkPNode order E n0 (composeX X (splitY a b)) lo (rset hi a qone) &&
      checkPNode order E n1 (composeX X (splitY b a)) lo (rset hi b qone)
  | .cut a c n0 n1, X, lo, hi =>
    regOk lo hi && regNonneg lo && regCutOk lo hi a c && checkPNode order E n0 X lo (rset hi a c) &&
      checkPNode order E n1 X (rset lo a c) hi
  | .boxes bs, X, lo, hi => regOk lo hi && regNonneg lo && coversRegion bs lo hi && bs.all (checkPBox order E X)
  | .flip b n, X, lo, hi =>
    regOk lo hi && regFlipOk lo hi b &&
      checkPNode order E n (composeX X (flipY b)) (rset lo b (qcompl (rget hi b))) (rset hi b (qcompl (rget lo b)))

/-- the check of a tree in a monomial chart: the region `[lo, hi]` of the coordinates `w`, gaps `g = w^M` -/
def checkMNode (order : List Nat) : SNode → Array (Array Nat) → Array (Int × Int) → Array (Int × Int) → Bool
  | .split a b n0 n1, M, lo, hi =>
    regOk lo hi && regSplitOk lo hi a b && checkMNode order n0 (splitM M a b) lo (rset hi a qone) &&
      checkMNode order n1 (splitM M b a) lo (rset hi b qone)
  | .cut a c n0 n1, M, lo, hi =>
    regOk lo hi && regCutOk lo hi a c && checkMNode order n0 M lo (rset hi a c) && checkMNode order n1 M (rset lo a c) hi
  | .boxes bs, M, lo, hi => regOk lo hi && coversRegion bs lo hi && bs.all (checkBox order M)
  | .flip b n, M, lo, hi =>
    regOk lo hi && regFlipOk lo hi b &&
      checkPNode order M n (flipY b) (rset lo b (qcompl (rget hi b))) (rset hi b (qcompl (rget lo b)))

/-! ### Cases by charts whose boxes may carry trees -/

/-- a box of a chart: the region `x_j = (a_j + b_j y_j) / d_j` (`box.a`, `box.b`, `box.d`) and either a plain identity
(`tree = none`, entries and terms in `box`) or a tree on the region (`box` without entries) -/
structure SBox where
  box : Box
  tree : Option SNode
  deriving Inhabited

/-- the boxes with an identity of a chart box: the box itself, or the leaves of its tree -/
def SBox.leaves (sb : SBox) : List Box :=
  match sb.tree with
  | none => [sb.box]
  | some nd => nd.leaves

/-- a chart with its boxes -/
structure SChart where
  par : Array Int
  boxes : Array SBox
  deriving Inhabited

/-- all boxes with an identity of a chart -/
def SChart.leaves (ch : SChart) : List Box := ch.boxes.toList.flatMap SBox.leaves

/-- a case by charts; `status = 1`: exported and checked here (some box has a tree, every certificate is supported) -/
structure SCase where
  order : List Nat
  tau : List Int
  bits : List Int
  status : Nat
  charts : Array SChart
  deriving Inhabited

/-- a gauge with its cases by charts -/
structure SPart where
  perm : List Nat
  cases : Array SCase
  deriving Inhabited

/-- the cases by charts with trees of a certificate file -/
structure SCert where
  id : Nat
  parts : Array SPart
  deriving Inhabited

/-- the check of a box of the chart with exponent matrix `E`: its identity, or its tree on the region of the box -/
def checkSBox (order : List Nat) (E : Array (Array Nat)) (sb : SBox) : Bool :=
  match sb.tree with
  | none => checkBox order E sb.box
  | some nd =>
    sb.box.a.size = 3 && sb.box.b.size = 3 && sb.box.d.size = 3 && sb.box.a.all (0 ≤ ·) && sb.box.b.all (0 < ·) &&
      sb.box.d.all (0 < ·) && checkMNode order nd E (boxLo sb.box) (boxHi sb.box)

/-- the check of a case: every chart is a rooted tree, the charts cover the chamber, the boxes of every chart cover the
unit cube, every box is checked (its identity, or its tree) -/
def checkSCase (cs : SCase) : Bool :=
  isPerm5 cs.order && chartsCover (cs.charts.toList.map (·.par)) &&
    cs.charts.all fun ch => parOk ch.par && coversCube (ch.boxes.map (·.box)) && match chartE ch.par with
      | some E => telescopeOk ch.par E && ch.boxes.all (checkSBox cs.order E)
      | none => false

/-- the check of all cases with `status = 1` -/
def checkSCert (c : SCert) : Bool := c.parts.all fun p => p.cases.all fun cs => cs.status != 1 || checkSCase cs

/-! ### Parsing (token format `lean/tools/export_cert_lean.py --trees`) -/

/-- a tree node -/
def snodeParse (t : Array Int) : Nat → Parser SNode
  | 0 => throw "tree too deep"
  | fuel + 1 => do
    let k ← nextNat t
    if k = 1 then
      let a ← nextNat t
      let b ← nextNat t
      let n0 ← snodeParse t fuel
      let n1 ← snodeParse t fuel
      return .split a b n0 n1
    else if k = 2 then
      let a ← nextNat t
      let cn ← next t
      let cd ← next t
      let n0 ← snodeParse t fuel
      let n1 ← snodeParse t fuel
      return .cut a (cn, cd) n0 n1
    else if k = 3 then
      let bs ← many t (boxParse t) t.size #[]
      return .boxes bs
    else if k = 4 then
      let b ← nextNat t
      let n ← snodeParse t fuel
      return .flip b n
    else throw "bad tree node"

/-- a chart box: `a[3] b[3] d[3]`, then `1 entries terms` (identity) or `2 node` (tree) -/
def sboxParse (t : Array Int) : Parser SBox := do
  let a ← nextN t 3
  let b ← nextN t 3
  let d ← nextN t 3
  let k ← nextNat t
  if k = 1 then
    let es ← many t (bentryParse t) t.size #[]
    let ts ← many t (termParse t) t.size #[]
    return ⟨⟨a.toArray, b.toArray, d.toArray, es, ts⟩, none⟩
  else if k = 2 then
    let nd ← snodeParse t 64
    return ⟨⟨a.toArray, b.toArray, d.toArray, #[], #[]⟩, some nd⟩
  else throw "bad box certificate"

/-- a chart -/
def schartParse (t : Array Int) : Parser SChart := do
  let par ← nextN t 4
  let boxes ← many t (sboxParse t) t.size #[]
  pure ⟨par.toArray, boxes⟩

/-- a case by charts -/
def scaseParse (t : Array Int) : Parser SCase := do
  let order ← nextNatN t 5
  let tau ← nextN t 6
  let nb ← nextNat t
  let bits ← nextN t nb
  let status ← nextNat t
  if status = 1 then
    let charts ← many t (schartParse t) t.size #[]
    pure ⟨order, tau, bits, 1, charts⟩
  else pure ⟨order, tau, bits, status, #[]⟩

/-- a gauge -/
def spartParse (t : Array Int) : Parser SPart := do
  let perm ← nextNatN t 6
  let cases ← many t (scaseParse t) t.size #[]
  pure ⟨perm, cases⟩

/-- the format tag of the tree data -/
def sformatTag : Int := 20261222

/-- the cases by charts with trees of a certificate -/
def scertParse (t : Array Int) : Parser SCert := do
  let tag ← next t
  if tag ≠ sformatTag then throw "bad format tag"
  let id ← nextNat t
  let parts ← many t (spartParse t) t.size #[]
  if (← get) ≠ t.size then throw "trailing data"
  pure ⟨id, parts⟩

/-- the tree data encoded by a string -/
def sparse (s : String) : Option SCert :=
  match scertParse (tokenize s) 0 with
  | .ok (c, _) => some c
  | .error _ => none

/-- the check of the tree data encoded by a string -/
def checkSStr (s : String) : Bool :=
  match sparse s with
  | some c => checkSCert c
  | none => false

/-- id, gauges, cases by charts, cases checked (status 1), charts, chart boxes, chart boxes with a tree, tree nodes,
boxes with an identity, entries -/
def ssummary (c : SCert) : List Nat :=
  let cases := c.parts.toList.flatMap fun p => p.cases.toList
  let charts := cases.flatMap fun cs => cs.charts.toList
  let sboxes := charts.flatMap fun ch => ch.boxes.toList
  let leaves := charts.flatMap SChart.leaves
  [c.id, c.parts.size, cases.length, (cases.filter fun cs => cs.status = 1).length, charts.length, sboxes.length,
    (sboxes.filter fun sb => sb.tree.isSome).length,
    (sboxes.map fun sb => match sb.tree with | some nd => nd.size | none => 0).sum, leaves.length,
    (leaves.map fun bx => bx.entries.size).sum]

/-- the summary of the tree data encoded by a string -/
def ssummaryStr (s : String) : List Nat :=
  match sparse s with
  | some c => ssummary c
  | none => []

/-! ### One chart box with its certificate (a test format: a record of the box prover) -/

/-- one box of a chart with its certificate: the chamber `order`, the chart `par` -/
structure STree where
  order : List Nat
  par : Array Int
  box : SBox
  deriving Inhabited

/-- the check of one chart box -/
def checkSTree (tr : STree) : Bool :=
  isPerm5 tr.order && parOk tr.par && match chartE tr.par with
    | some E => telescopeOk tr.par E && checkSBox tr.order E tr.box
    | none => false

/-- the format tag of one chart box -/
def streeTag : Int := 20261223

/-- one chart box: `20261223 order[5] par[4] box` -/
def streeParse (t : Array Int) : Parser STree := do
  let tag ← next t
  if tag ≠ streeTag then throw "bad format tag"
  let order ← nextNatN t 5
  let par ← nextN t 4
  let box ← sboxParse t
  if (← get) ≠ t.size then throw "trailing data"
  pure ⟨order, par.toArray, box⟩

/-- the chart box encoded by a string -/
def stparse (s : String) : Option STree :=
  match streeParse (tokenize s) 0 with
  | .ok (c, _) => some c
  | .error _ => none

/-- the check of the chart box encoded by a string -/
def checkSTreeStr (s : String) : Bool :=
  match stparse s with
  | some c => checkSTree c
  | none => false

end ProdCert
