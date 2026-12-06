import Goldbach.DoubleSieve7PublishedBound
import Goldbach.DoubleSieve6Defs

/-! Statement shapes for the conditional port. -/

namespace Goldbach.DS7

open Finset MeasureTheory DS5Plan

noncomputable section

def spectralTypeI2Circle : Prop :=
  PublishedKloostermanBoundWith (1 / 2) → DirichletLZerosOnLine →
    ∀ (a σ ρ level K : ℝ) (family : ℕ → Set TwoSmoothBox),
      0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 0 < level → 1 ≤ K →
      HasMaskedTwists family →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
        ∀ (A : Finset ℕ) (b : TwoSmoothBox) (arc : ℝ → ArcData),
          A ⊆ Icc X (Y X) → x X ^ a ≤ m A →
          b ∈ family X → FixedBox X b K → b.short ≤ x X ^ (1 / 4 - σ) →
          (∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α)) →
          MeasurableSet (spectrum X A level (x X ^ ρ) arc) →
          (∫ α in spectrum X A level (x X ^ ρ) arc, ‖boxSum X b α‖ ^ 2) ≤ C * x X ^ (1 - δ)

def spectralTypeI2Grid : Prop :=
  PublishedKloostermanBoundWith (1 / 2) → DirichletLZerosOnLine →
    ∀ (a σ ρ K : ℝ) (family : ℕ → Set TwoSmoothBox),
      0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 1 ≤ K →
      HasMaskedTwists family →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
        ∀ (A : Finset ℕ) (b : TwoSmoothBox),
          A ⊆ Icc X (Y X) → x X ^ a ≤ m A →
          b ∈ family X → FixedBox X b K → b.short ≤ x X ^ (1 / 4 - σ) →
          gridMean (P X) (srUpper X A (x X ^ ρ)) (boxSum X b) ≤ C * x X ^ (1 - δ)

/-- The score grid keeps its quarter cutoff. The analytic application trims
the marked prime columns before invoking the strict short-side estimate. -/
structure Grid.Valid (g : DS6.Grid) (t : ℚ) : Prop where
  denominator_pos : 0 < g.denominator
  exponent_eq : g.exponent = t
  typeI : (g.typeILimit : ℚ) / g.denominator ≤ (1 + t) / 2
  short : (g.shortLimit : ℚ) / g.denominator ≤ 1 / 4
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

/-- A signed two-mesh witness with the original score, terminal charge and
allowance. Each slot uses its own quarter-valid grid. -/
structure Certificate (w : DS6.Witness) : Prop where
  range : (1 / 8 : ℚ) < w.exponent ∧ w.exponent < 1 / 7
  leftGrid : Grid.Valid w.leftGrid w.exponent
  rightGrid : Grid.Valid w.rightGrid w.exponent
  firstScale : w.tables.first.Valid
  pairScales : ∀ pair ∈ w.tables.pairs, pair.1.Valid ∧ pair.2.Valid
  lastScale : ∀ D ∈ w.tables.lastRight.toList, D.Valid
  prime : DS6.Table.score w.leftGrid w.tables.first .prime = 1
  peak : 0 ≤ w.peak
  terminal : w.state.terminalBound w.terminalSlot w.peak w.leftGrid.openType w.rightGrid.openType
  margin : 0 < w.margin ∧ (w.margin : ℝ) ≤ w.net

end

end Goldbach.DS7
