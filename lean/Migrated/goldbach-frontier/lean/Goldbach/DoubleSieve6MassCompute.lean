import Mathlib.Data.Nat.Choose.Basic

/-! Natural-number implementation of the directed simplex quadrature. -/

namespace Goldbach.DS6.Finite

abbrev massUnit : ℕ := 10 ^ 22
abbrev ratioUnit : ℕ := 1024

def upDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- The inputs in one cubature block have the same barycentric denominator
and the same magnitude and sign of their weight. -/
structure MassBlock where
  nodeDen : ℕ
  nodes : List (List ℕ)
  weightPos : ℕ
  weightNeg : ℕ

structure MassRule where
  weightDen : ℕ
  blocks : List MassBlock

/-- Ordered tuples of the specified length and sum. -/
def weakCompositions : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | k + 1, n => (List.range (n + 1)).flatMap fun i =>
      (weakCompositions k (n - i)).map (i :: ·)

/-- A common denominator absorbs every binomial denominator in the rule. -/
def massRule (k s : ℕ) : MassRule :=
  ⟨4 ^ s * (k + 2 * s).factorial, (List.range (s + 1)).map fun j =>
    let d := k + 2 * (s - j)
    let w := (k + 2 * s).choose j * (k - 1).factorial * d ^ (2 * s + 1)
    let nodes := (weakCompositions k (s - j)).map (List.map fun i => 1 + 2 * i)
    if j % 2 = 0 then ⟨d, nodes, w, 0⟩ else ⟨d, nodes, 0, w⟩⟩

/-- Numerator of the signed rule's total variation. -/
def MassRule.variation (rule : MassRule) : ℕ :=
  (rule.blocks.map fun b => b.nodes.length * (b.weightPos + b.weightNeg)).sum

/-- Multiply a finite coefficient row by `(1 - a z)⁻¹` at its stored order. -/
def geomStep (a : ℕ) (coeffs : List ℕ) : List ℕ :=
  (coeffs.foldl (fun (prev, rev) b =>
    let next := b + a * prev
    (next, next :: rev)) (0, [])).2.reverse

/-- Degree-`r` coefficient of the product of the geometric series. -/
def geomCoeff (q : List ℕ) (r : ℕ) : ℕ :=
  (q.foldl (fun row a => geomStep a row) (1 :: List.replicate r 0))[r]!

/-- The columns contain the integer numerators of each coordinate at the
vertices. All entries use the same `unitDen`. -/
structure MassInput where
  unitDen : ℕ
  columns : List (List ℕ)
  volumeNum : ℕ
  volumeDen : ℕ

def MassInput.midpoints (T : MassInput) : List ℕ :=
  T.columns.map fun col => col.min?.getD 0 + col.max?.getD 0

def MassInput.ratios (T : MassInput) : List ℕ :=
  T.columns.map fun col => upDiv (ratioUnit * (col.max?.getD 0 - col.min?.getD 0)) (col.min?.getD 0 + col.max?.getD 0)

def dotNat : List ℕ → List ℕ → ℕ
  | a :: restA, b :: restB => a * b + dotNat restA restB
  | _, _ => 0

def nodeProduct (node : List ℕ) : List (List ℕ) → ℕ
  | [] => 1
  | col :: cols => dotNat node col * nodeProduct node cols

def MassInput.nodeFloor (T : MassInput) (d : ℕ) (node : List ℕ) : ℕ :=
  (T.unitDen * d) ^ T.columns.length * massUnit / nodeProduct node T.columns

def MassInput.nodeSum (T : MassInput) (block : MassBlock) : ℕ :=
  let num := (T.unitDen * block.nodeDen) ^ T.columns.length * massUnit
  block.nodes.foldl (fun total node => total + num / nodeProduct node T.columns) 0

/-- The signed quadrature at downward-rounded nodes, stored as separate
nonnegative numerators with the common rule denominator. -/
def MassInput.quadrature (T : MassInput) (rule : MassRule) : ℕ × ℕ :=
  rule.blocks.foldl (fun (pos, neg) block =>
    let nodeSum := T.nodeSum block
    (pos + block.weightPos * nodeSum, neg + block.weightNeg * nodeSum)) (0, 0)

/-- The geometric tail test and the directed mass enclosure in fixed units.
The tolerance affects the choice of the order prior to checking. -/
def MassInput.bounds (T : MassInput) (rule : MassRule) (r : ℕ) : Option (ℕ × ℕ) :=
  let q := T.ratios
  let gap := (r + 1) * ratioUnit - (r + T.columns.length) * q.max?.getD 0
  if gap = 0 then none else
    let tailNum := geomCoeff q r * ratioUnit * (r + 1)
    let errorFactor := ratioUnit ^ r * gap * T.midpoints.prod
    let errNum := (rule.weightDen + rule.variation) * tailNum * (2 * T.unitDen) ^ T.columns.length * massUnit +
      rule.variation * errorFactor
    let (pos, neg) := T.quadrature rule
    let den := rule.weightDen * errorFactor * T.volumeDen
    let lo := (pos * errorFactor - (neg * errorFactor + errNum)) * T.volumeNum / den
    let hi := upDiv ((pos * errorFactor + errNum - neg * errorFactor) * T.volumeNum) den
    some (lo, hi)

def MassInput.check (T : MassInput) (rule : MassRule) (r lo hi : ℕ) : Bool :=
  T.bounds rule r == some (lo, hi)

/-- One generated simplex and its directed mass endpoints. -/
structure MassRow where
  input : MassInput
  order : ℕ
  low : ℕ
  high : ℕ

def MassRow.check (degree : ℕ) (row : MassRow) : Bool :=
  row.input.check (massRule degree row.order) (2 * row.order + 2) row.low row.high


end Goldbach.DS6.Finite
