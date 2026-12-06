import Goldbach.DoubleSieve5Defs

/-! The X2 score, comparison, and certificate interfaces. The two slots may
use different grids at the same roughness exponent. -/

namespace Goldbach.DS6

open Finset MeasureTheory
open scoped Classical

noncomputable section

inductive Slot
  | left
  | right
  deriving DecidableEq

/-- One physical order of a decomposed factor against a whole factor. -/
structure Term (α β : Type) where
  slot : Slot
  coefficient : ℝ
  left : α → ℝ
  right : β → ℝ

def tensorValue {α β : Type} (terms : List (Term α β)) (x : α) (y : β) : ℝ :=
  (terms.map fun b => b.coefficient * (b.left x * b.right y)).sum

def tensorMean {α β : Type} (meanLeft : (α → ℝ) → ℝ) (meanRight : (β → ℝ) → ℝ)
    (terms : List (Term α β)) : ℝ :=
  (terms.map fun b => b.coefficient * (meanLeft b.left * meanRight b.right)).sum

def indicator {α : Type} (p : α) (x : α) : ℝ := if x = p then 1 else 0

def offPrime {α β : Type} (p : α) (q : β) (x : α) (y : β) : Prop := ¬ (x = p ∧ y = q)

/-- The current tensor and the two residuals in their original slots. -/
structure ResidualState (α β : Type) where
  terms : List (Term α β)
  left : α → ℝ
  right : β → ℝ

def ResidualState.start {α β : Type} (p : α) (q : β) (D : α → ℝ) : ResidualState α β where
  terms := [⟨.left, 1, D, indicator q⟩]
  left x := max 0 (D x - indicator p x)
  right := indicator q

def ResidualState.subtractRight {α β : Type} (s : ResidualState α β) (D : β → ℝ) :
    ResidualState α β where
  terms := ⟨.right, -1, s.left, D⟩ :: s.terms
  left := s.left
  right y := max 0 (s.right y - D y)

def ResidualState.subtractLeft {α β : Type} (s : ResidualState α β) (D : α → ℝ) :
    ResidualState α β where
  terms := ⟨.left, -1, D, s.right⟩ :: s.terms
  left x := max 0 (s.left x - D x)
  right := s.right

/-- The indicated slot contains the decomposed constant in the correction. -/
def ResidualState.corrected {α β : Type} (s : ResidualState α β) (slot : Slot) (peak : ℝ) :
    List (Term α β) :=
  match slot with
  | .left => ⟨.left, -peak, fun _ => 1, s.right⟩ :: s.terms
  | .right => ⟨.right, -peak, s.left, fun _ => 1⟩ :: s.terms

def ResidualState.terminalBound {α β : Type} (s : ResidualState α β) (slot : Slot)
    (peak : ℝ) (leftTypes : α → Prop) (rightTypes : β → Prop) : Prop :=
  match slot with
  | .left => ∀ x, leftTypes x → s.left x ≤ peak
  | .right => ∀ y, rightTypes y → s.right y ≤ peak

/-- The first left score is followed by right/left pairs and an optional final
right score. This records the order without equating the two slot types. -/
structure Chain (L R : Type) where
  first : L
  pairs : List (R × L)
  lastRight : Option R

def Chain.eval {α β L R : Type} (c : Chain L R) (p : α) (q : β)
    (leftScore : L → α → ℝ) (rightScore : R → β → ℝ) : ResidualState α β :=
  let s := c.pairs.foldl (fun s pair =>
    (s.subtractRight (rightScore pair.1)).subtractLeft (leftScore pair.2))
    (ResidualState.start p q (leftScore c.first))
  match c.lastRight with
  | none => s
  | some D => s.subtractRight (rightScore D)

def symmetricValue {α : Type} (K : α → α → ℝ) (x y : α) : ℝ :=
  (K x y + K y x) / 2

def rowCorrected {α : Type} (K : α → α → ℝ) (b : α → ℝ) (x y : α) : ℝ :=
  symmetricValue K x y - (b x + b y) / 2

/-- The positive part of the maximum over the off-prime part of the row.
The adjoined zero also supplies the value of an empty row. -/
def rowMaximum {α : Type} [Fintype α] (p : α) (K : α → α → ℝ) (x : α) : ℝ :=
  (insert 0 ((univ.filter (offPrime p p x)).image (symmetricValue K x))).sup'
    (insert_nonempty _ _) id

/-! ## The exact score and its limiting mean -/

structure Grid where
  denominator : ℕ
  rough : ℕ
  typeILimit : ℕ
  shortLimit : ℕ
  primeKnots : List ℕ
  groupKnots : List ℕ
  aggregateKnots : List ℕ
  sideKnots : List ℕ

def Grid.exponent (g : Grid) : ℚ := (g.rough : ℚ) / g.denominator

/-- The analytic cutoffs leave strict slack when the target-set exponent is
chosen above `t`. Knots are in integer coordinates on the common denominator. -/
structure Grid.Valid (g : Grid) (t : ℚ) : Prop where
  denominator_pos : 0 < g.denominator
  exponent_eq : g.exponent = t
  typeI : (g.typeILimit : ℚ) / g.denominator ≤ (1 + t) / 2
  short : (g.shortLimit : ℚ) / g.denominator ≤ 1 / 8 + t / 4
  prime_order : g.primeKnots.Pairwise (· < ·)
  group_order : g.groupKnots.Pairwise (· < ·)
  aggregate_order : g.aggregateKnots.Pairwise (· < ·)
  side_order : g.sideKnots.Pairwise (· < ·)
  first_prime : g.primeKnots.head? = some g.rough
  knots_le : ∀ b ∈ g.primeKnots ++ g.groupKnots, b ≤ g.denominator
  typeI_wall : g.typeILimit ∈ g.groupKnots
  short_wall : g.shortLimit ≤ g.rough ∨ g.shortLimit ∈ g.primeKnots
  aggregate_walls : ∀ b ∈ g.aggregateKnots, b ∈ g.groupKnots
  side_walls : ∀ b ∈ g.sideKnots, b ∈ g.groupKnots

/-- At a knot the bin on its right is chosen. -/
def Grid.bin (g : Grid) (knots : List ℕ) (u : ℝ) : ℕ :=
  (knots.filter fun b => decide ((b : ℝ) ≤ g.denominator * u)).length

def Grid.primeCell (g : Grid) (u : ℝ) : ℕ := g.bin g.primeKnots u - 1

inductive RoughType
  | prime
  | composite (k : ℕ) (coordinates : Fin k → ℝ)

/-- Full-dimensional chambers cover the composite types away from the walls
used in the finite check. The prime is included separately. -/
def Grid.openType (g : Grid) : RoughType → Prop
  | .prime => True
  | .composite k u =>
    2 ≤ k ∧ Monotone u ∧ (∑ i, u i) = 1 ∧ (∀ i, (g.exponent : ℝ) ≤ u i) ∧
      (∀ i, ∀ b ∈ g.shortLimit :: g.primeKnots, g.denominator * u i ≠ (b : ℝ)) ∧
      ∀ s ∈ DS5Plan.properGroups, ∀ b ∈ g.groupKnots,
        g.denominator * (∑ i ∈ s, u i) ≠ (b : ℝ)

inductive Key
  | constant
  | typeI (cells : List ℕ) (aggregate : Option ℕ)
  | full (cell : ℕ)
  | split (cell smaller : ℕ) (larger : Option ℕ)
  deriving DecidableEq

structure Table where
  scale : ℕ
  entries : List (Key × ℤ)

def Table.coeff (D : Table) (key : Key) : ℤ :=
  (D.entries.map fun entry => if entry.1 = key then entry.2 else 0).sum

def Table.Valid (D : Table) : Prop := 0 < D.scale

def Table.score (g : Grid) (D : Table) : RoughType → ℝ
  | .prime => (D.coeff .constant : ℝ) / D.scale
  | .composite k u =>
    let cell := fun i => g.primeCell (u i)
    let weight := fun s : Finset (Fin k) => ∑ i ∈ s, u i
    let old := ∑ s ∈ DS5Plan.properGroups,
      if g.denominator * weight s < (g.typeILimit : ℝ) then
        let cells := (s.toList.map cell).insertionSort (· ≤ ·)
        let aggregate := if s.card = 1 ∨ g.aggregateKnots = [] then none
          else some (g.bin g.aggregateKnots (weight s))
        D.coeff (.typeI cells aggregate)
      else 0
    let marked := univ.filter fun i => g.denominator * u i < (g.shortLimit : ℝ)
    let sides := fun i =>
      let rest := univ.erase i
      rest.powerset.filter fun s => s.Nonempty ∧ s ≠ rest
    let full := ∑ i ∈ marked, (sides i).card * D.coeff (.full (cell i))
    let splits := ∑ i ∈ marked, ∑ s ∈ sides i,
      let a := weight s
      let b := weight (univ.erase i \ s)
      let lo := g.bin g.sideKnots (min a b)
      let hi := g.bin g.sideKnots (max a b)
      D.coeff (.split (cell i) lo none) + D.coeff (.split (cell i) lo (some hi))
    (((D.coeff .constant + old + full : ℤ) : ℝ) + (splits : ℝ) / 2) / D.scale

def sortedSlice (t : ℚ) (k : ℕ) : Set (Fin k → ℝ) :=
  {u | Monotone (DS5Plan.closeSlice u) ∧ ∀ i, (t : ℝ) ≤ DS5Plan.closeSlice u i}

/-- The prime atom has mass one. The composite density is integrated in the
sorted chart with the last coordinate eliminated. -/
def typeMean (t : ℚ) (f : RoughType → ℝ) : ℝ :=
  f .prime + ∑ k ∈ Icc 1 (⌈(1 / t : ℚ)⌉₊ - 2),
    ∫ u : Fin k → ℝ in sortedSlice t k,
      f (.composite (k + 1) (DS5Plan.closeSlice u)) / ∏ i, DS5Plan.closeSlice u i

structure Witness where
  exponent : ℚ
  leftGrid : Grid
  rightGrid : Grid
  tables : Chain Table Table
  terminalSlot : Slot
  peak : ℚ
  margin : ℚ

def Witness.state (w : Witness) : ResidualState RoughType RoughType :=
  w.tables.eval .prime .prime (Table.score w.leftGrid) (Table.score w.rightGrid)

def Witness.terms (w : Witness) : List (Term RoughType RoughType) :=
  w.state.corrected w.terminalSlot w.peak

def allowance : ℝ := 1 / 10 ^ 12

/-- Signed mean after paying the selected terminal charge and the total
allowance for realizing the type comparison arithmetically. -/
def Witness.net (w : Witness) : ℝ :=
  tensorMean (typeMean w.exponent) (typeMean w.exponent) w.terms - allowance

structure Certificate (w : Witness) : Prop where
  range : (1 / 8 : ℚ) < w.exponent ∧ w.exponent < 1 / 7
  leftGrid : w.leftGrid.Valid w.exponent
  rightGrid : w.rightGrid.Valid w.exponent
  firstScale : w.tables.first.Valid
  pairScales : ∀ pair ∈ w.tables.pairs, pair.1.Valid ∧ pair.2.Valid
  lastScale : ∀ D ∈ w.tables.lastRight.toList, D.Valid
  prime : Table.score w.leftGrid w.tables.first .prime = 1
  peak : 0 ≤ w.peak
  terminal : w.state.terminalBound w.terminalSlot w.peak w.leftGrid.openType w.rightGrid.openType
  margin : 0 < w.margin ∧ (w.margin : ℝ) ≤ w.net

/-! ## The finite mixed test and the arithmetic contracts -/

def trapezoid (lo hi width u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - lo) / width) ((hi - u) / width)))

def commonCutoff (slot : Slot) (X n : ℕ) : ℝ :=
  let width := x X / 1000
  match slot with
  | .left => trapezoid (x X / 4) (x X / 2) width n
  | .right => trapezoid (x X / 2) (x X) width n

structure Branch where
  slot : Slot
  coefficient : ℝ
  decomposed : DSWeight
  whole : DSWeight
  profile : DSWeight

def Branch.physicalValue (b : Branch) (X j k : ℕ) : ℝ :=
  match b.slot with
  | .left => b.decomposed X j * b.whole X k
  | .right => b.whole X j * b.decomposed X k

def Branch.center (b : Branch) (p : SRParams) (X n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then
    ((b.whole X n - b.profile X n * modelR (srR₀ X p) n : ℝ) : ℂ) else 0

def Branch.correlation (b : Branch) (f : ℕ → ℂ) (X n : ℕ) : ℝ :=
  match b.slot with
  | .left => (addCount (dsWC b.decomposed X) f (Y X) n).re
  | .right => (addCount f (dsWC b.decomposed X) (Y X) n).re

def Branch.mixed (b : Branch) (p : SRParams) (X : ℕ) (A : Finset ℕ) : ℝ :=
  srAvg X (grid (P X)) fun k =>
    dsMixed (expSum (b.center p X) (Y X)) b.decomposed X k * ‖gridFourier (Aℤ A) (P X) k‖

def Targets (X : ℕ) (a : ℝ) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.card = ⌈x X ^ a⌉₊

def physicalComparison {ι : Type} [Fintype ι] (B : ι → Branch) : Prop :=
  sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    ∑ i, (B i).coefficient * (B i).correlation (dsWC (B i).whole X) X n ≤ 0

def modelLowerBound {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams) (c : ℝ) : Prop :=
  sr2Eventually fun X => ∀ n ∈ dsTargetSet X, c * x X ≤
    ∑ i, (B i).coefficient * ((B i).correlation (dsWC (B i).whole X) X n -
      (B i).correlation ((B i).center p X) X n)

def centeredGap {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams) (c : ℝ) : Prop :=
  sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    ∑ i, (B i).coefficient * (B i).correlation ((B i).center p X) X n ≤ -(c * x X)

def branchBound (b : Branch) (p : SRParams) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → sr2Eventually fun X => ∀ A : Finset ℕ, Targets X a A →
    b.mixed p X A < ε * x X * m A

/-- The arithmetic realization supplies the comparison, model lower bound,
and a branch estimate for each summand at one common record. -/
def analyticInputs (w : Witness) : Prop :=
  DirichletLZerosOnLine → Certificate w → ∀ a : ℝ, (w.exponent : ℝ) < a → a < 1 / 6 →
    ∃ (n : ℕ) (B : Fin n → Branch) (p : SRParams) (c : ℝ),
      0 < c ∧ physicalComparison B ∧ modelLowerBound B p c ∧ ∀ i, branchBound (B i) p a

end

end Goldbach.DS6
