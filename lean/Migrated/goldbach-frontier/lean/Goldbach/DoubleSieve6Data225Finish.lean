import Goldbach.DoubleSieve6Data225ChargeSound
import Goldbach.DoubleSieve6Data225PriceValues

/-! Combine the six degree bounds, the prime atom, and the exact X2 margin. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory
open scoped Classical

noncomputable section

def compactDegreeInterval (n : ℕ) (b : CompactComponent) : Interval :=
  match n with
  | 1 => compactPairInterval (compactDegreePriceD2 b)
  | 2 => compactPairInterval (compactDegreePriceD3 b)
  | 3 => compactPairInterval (compactDegreePriceD4 b)
  | 4 => compactPairInterval (compactDegreePriceD5 b)
  | 5 => compactPairInterval (compactDegreePriceD6 b)
  | 6 => compactPairInterval (compactDegreePriceD7 b)
  | _ => ⟨0, 0⟩

private theorem compactDegrees : ⌈(1 / compact225.exponent : ℚ)⌉₊ - 2 = 6 := by
  have h : ⌈(1 / compact225.exponent : ℚ)⌉₊ = 8 := by
    apply (Nat.ceil_eq_iff (by decide : (8 : ℕ) ≠ 0)).mpr
    norm_num [compact225]
  rw [h]

private theorem compactIndexSet : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide +kernel

/-- Per-degree estimates required to assemble the mean. -/
def CompactDegreePrices : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∀ b : CompactComponent,
    (compactDegreeInterval n b).Contains (∫ x : Fin n → ℝ in sortedSlice compact225.exponent n,
      compactFunction b (.composite (n+1) (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i)

def CompactDegreePeaks : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 7 → ∀ u : Fin k → ℝ, compactGrid.openType (.composite k u) →
    compactFunction .residual3 (.composite k u) ≤ 6

/-- The exact signed and residual means lie in the recorded intervals. -/
theorem compact225_intervals_of_degrees (prices : CompactDegreePrices) : Compact225Intervals := by
  apply compact225_intervals_of_components
  intro b
  let P : Interval := ⟨compactPrimeReference b, compactPrimeReference b⟩
  have hp : P.Contains (compactFunction b .prime) := by simp [P, Interval.Contains, compactPrime_value]
  have hn : ∀ n ∈ Finset.Icc 1 (⌈(1 / compact225.exponent : ℚ)⌉₊ - 2),
      (compactDegreeInterval n b).Contains (∫ x : Fin n → ℝ in sortedSlice compact225.exponent n,
        compactFunction b (.composite (n+1) (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) := by
    intro n hn
    rw [compactDegrees, Finset.mem_Icc] at hn
    obtain ⟨h₁, h₂⟩ := hn
    exact prices n h₁ h₂ b
  have h := typeMean_interval (t := compact225.exponent) (compactFunction b) P (fun n => compactDegreeInterval n b) hp hn
  rw [compactDegrees, compactIndexSet] at h
  have hl : (compactInterval b).low ≤ P.low + ∑ n ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), (compactDegreeInterval n b).low := by
    cases b <;> norm_num [P, compactPrimeReference, compactInterval, d1, d2, d3, d4, r1, r2, r3, r4,
      compactDegreeInterval, compactPairInterval, compactDegreePriceD2, compactDegreePriceD3, compactDegreePriceD4,
      compactDegreePriceD5, compactDegreePriceD6, compactDegreePriceD7, DS5Score.Lanes.value, Finset.sum_insert]
  have hh : P.high + ∑ n ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), (compactDegreeInterval n b).high ≤ (compactInterval b).high := by
    cases b <;> norm_num [P, compactPrimeReference, compactInterval, d1, d2, d3, d4, r1, r2, r3, r4, u4,
      compactDegreeInterval, compactPairInterval, compactDegreePriceD2, compactDegreePriceD3, compactDegreePriceD4,
      compactDegreePriceD5, compactDegreePriceD6, compactDegreePriceD7, DS5Score.Lanes.value, Finset.sum_insert]
  exact ⟨hl.trans h.1, h.2.trans hh⟩

/-- The final left residual has peak at most six on every frozen open type. -/
theorem compact225_terminal_of_degrees (peaks : CompactDegreePeaks) : compact225.state.terminalBound compact225.terminalSlot compact225.peak
    compact225.leftGrid.openType compact225.rightGrid.openType := by
  change ∀ x, compactGrid.openType x → compactFunction .residual3 x ≤ (compact225.peak : ℝ)
  intro x h
  have hpeak : (compact225.peak : ℝ) = 6 := by norm_num [compact225]
  rw [hpeak]
  cases x with
  | prime => norm_num [compactPrime_value, compactPrimeReference]
  | composite k u =>
    obtain ⟨h₁, h₂⟩ := openType_degree compact225_grid compact225_range.1 h
    exact peaks k h₁ h₂ u h

theorem compact225_certificate_of_degrees (prices : CompactDegreePrices) (peaks : CompactDegreePeaks) :
    Certificate compact225 :=
  compact225_certificate_of_checks (compact225_intervals_of_degrees prices) (compact225_terminal_of_degrees peaks)

end
end Goldbach.DS6.Finite
