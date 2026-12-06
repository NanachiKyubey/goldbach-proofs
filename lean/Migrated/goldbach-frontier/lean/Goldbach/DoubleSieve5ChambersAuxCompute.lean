import Goldbach.DoubleSieve5ScoreAuxBounds
import Mathlib.Data.Nat.Choose.Basic

/-! Natural-number volume and first-moment rows, outward rounding, and the
four accumulators used for the semantic certificate. -/

namespace Goldbach.DS5Chambers

open DS5Score

/-- Uniform volume and unnormalized first moments share a denominator. -/
structure Moments where
  denominator : ℕ
  volume : ℕ
  first : List ℕ

/-- Equal lower and upper offset words describe an exact chamber.
The most significant subset index uses the same bit convention as `mask`. -/
structure Piece where
  lower : ℕ
  upper : ℕ
  moments : Moments

def momentScale : ℕ := 10 ^ 18

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def multiplicity (cells : List ℕ) : ℕ :=
  (cells.eraseDups.map fun b => (cells.count b).factorial).prod

/-- These quantities depend on the labels but not on the chamber. -/
structure MassPlan where
  factor : ℕ
  slopes : List ℕ
  divisor : ℕ
  multiplicity : ℕ
  deriving BEq

def massPlan (cells : List ℕ) : MassPlan :=
  let q := (cells.map (· + 1)).prod
  let indices := List.finRange cells.length
  let atEnd := fun i : Fin cells.length => cells[i.val] + 1
  let coeff := fun i =>
    2 * (q / atEnd i) -
      (indices.map fun j => if i = j then 0 else q / (atEnd i * atEnd j)).sum
  let mult := multiplicity cells
  ⟨2 * q, indices.map coeff, 2 * q * cells.prod * mult, mult⟩

def massUpperFrom (H : ℕ) (p : MassPlan) (m : Moments) : ℕ :=
  let adjustment := (p.slopes.zipWith Nat.mul m.first).foldl Nat.add 0
  let numerator := momentScale * H * (p.factor * m.volume - adjustment)
  ceilDiv numerator (p.divisor * m.denominator)

def massUpper (H : ℕ) (cells : List ℕ) (m : Moments) : ℕ := massUpperFrom H (massPlan cells) m

def massLowerFrom (H : ℕ) (cells : List ℕ) (mult : ℕ) (m : Moments) : ℕ :=
  let factors := (cells.zipIdx.map fun (b, i) => b * m.volume + m.first.getD i 0).prod
  momentScale * H * m.volume ^ (cells.length + 1) /
    (m.denominator * mult * factors)

def massLower (H : ℕ) (cells : List ℕ) (m : Moments) : ℕ :=
  massLowerFrom H cells (multiplicity cells) m

def wholeMoments (k r : ℕ) : Moments :=
  let terms := (List.range (r + 1)).map fun j =>
    let a := k.choose j * (r - j) ^ (k - 1)
    if j % 2 = 0 then (⟨a, 0⟩ : Lanes) else ⟨0, a⟩
  let v := (Lanes.sum terms).positive
  ⟨k * (k - 1).factorial, k * v, List.replicate k (r * v)⟩

/-- Reciprocal expansion through order four on an extreme slice. The
upper extreme has a positive geometric tail. -/
def extremeUpper (H : ℕ) (cells : List ℕ) (r : ℕ) : ℕ :=
  let first := r == 1
  let base := if first then cells else cells.map (· + 1)
  let den := base.foldl Nat.lcm 1
  let poly := base.foldl (fun p b => (List.range 5).map fun j =>
    ((List.range (j + 1)).map fun i => (p.getD (j - i) 0) * i.factorial * (den / b) ^ i).sum)
    [1, 0, 0, 0, 0]
  let k := cells.length
  let fact := (k + 3).factorial
  let common := fact * den ^ 4
  let pieces := (List.range 5).map fun j =>
    let x := poly.getD j 0 * den ^ (4 - j) * (fact / (k - 1 + j).factorial)
    if first && j % 2 == 1 then (⟨0, x⟩ : Lanes) else ⟨x, 0⟩
  let num := (Lanes.sum pieces).positive
  let (n, d) :=
    if first then (num, common) else
      let m := base.foldl min (base.headD 0)
      let tail := m ^ 4 * (m - 1)
      (num * tail * (k - 1).factorial + common, common * tail * (k - 1).factorial)
  ceilDiv (momentScale * H * n) (d * base.prod * multiplicity cells)

structure Totals where
  sign : Bool
  posUpper : ℕ
  negUpper : ℕ
  negLower : ℕ
  lossUpper : ℕ
  deriving BEq

def Totals.zero : Totals := ⟨true, 0, 0, 0, 0⟩

def Totals.add (a b : Totals) : Totals :=
  ⟨a.sign && b.sign, a.posUpper + b.posUpper, a.negUpper + b.negUpper,
    a.negLower + b.negLower, a.lossUpper + b.lossUpper⟩

/-- The loss lane has an extra denominator, `priceDen`. The other lanes
are in units of the doubled score numerator times the mass scale. -/
def charge (priceNum priceDen : ℕ) (iv : Interval) (lowMass highMass : ℕ) : Totals :=
  ⟨iv.lo.neg ≤ iv.lo.pos, highMass * iv.hi.positive, highMass * iv.lo.negative,
    lowMass * iv.hi.negative,
    highMass * max (priceDen * iv.lo.negative) (priceNum * iv.hi.positive)⟩

def evalPreparedRow (g : Grid) (k r : ℕ) (pieces : List Piece)
    (priceNum priceDen : ℕ) (cells : List ℕ) (prepared : Prepared) (mass : MassPlan) : Totals :=
  let extreme := r == 1 || r + 1 == k
  let extremeCap := if extreme then extremeUpper g.H cells r else 0
  pieces.foldl (fun totals piece =>
    let iv := bounds prepared piece.lower piece.upper
    let up := massUpperFrom g.H mass piece.moments
    let dn := massLowerFrom g.H cells mass.multiplicity piece.moments
    let cap := if extreme then min extremeCap up else up
    totals.add (charge priceNum priceDen iv dn cap)) Totals.zero

def evalRow (g : Grid) (τ : NatTable) (k r : ℕ) (pieces : List Piece)
    (priceNum priceDen : ℕ) (cells : List ℕ) : Totals :=
  evalPreparedRow g k r pieces priceNum priceDen cells
    (prepare g τ (fun i : Fin k => cells.getD i.val 0) r) (massPlan cells)

def evalChunk (g : Grid) (τ : NatTable) (k r : ℕ) (pieces : List Piece)
    (priceNum priceDen : ℕ) (rows : List (List ℕ)) : Totals :=
  rows.foldl (fun totals cells => totals.add (evalRow g τ k r pieces priceNum priceDen cells))
    Totals.zero

/-- Check the natural-number score plan once per row. The reduction of the
mass accumulators can then use the literal plan without rebuilding it. -/
structure StagedRow where
  cells : List ℕ
  score : Prepared
  mass : MassPlan

def plansMatch (g : Grid) (τ : NatTable) (k r : ℕ) (rows : List StagedRow) : Bool :=
  rows.all fun row =>
    (prepare g τ (fun i : Fin k => row.cells.getD i.val 0) r).normalize == row.score &&
      massPlan row.cells == row.mass

def evalPreparedChunk (g : Grid) (k r : ℕ) (pieces : List Piece)
    (priceNum priceDen : ℕ) (rows : List StagedRow) : Totals :=
  rows.foldl (fun totals row =>
    totals.add (evalPreparedRow g k r pieces priceNum priceDen row.cells row.score row.mass)) Totals.zero

end Goldbach.DS5Chambers
