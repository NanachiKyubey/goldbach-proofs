import Goldbach.DoubleSieve7Data150Finish
import Goldbach.DoubleSieve7Data150DegreeChargeD2Values
import Goldbach.DoubleSieve7Data150DegreeChargeD3Values
import Goldbach.DoubleSieve7Data150DegreeChargeD4Values
import Goldbach.DoubleSieve7Data150DegreeChargeD5Values
import Goldbach.DoubleSieve7Data150DegreeChargeD6Values
import Goldbach.DoubleSieve7Data150DegreeChargeD7Values

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

def w150DegreeIntervals (b : Component) : ℕ → Interval
  | 1 => priceInterval 20000000 (w150D2Charge b)
  | 2 => priceInterval 20000000 (w150D3Charge b)
  | 3 => priceInterval 20000000 (w150D4Charge b)
  | 4 => priceInterval 20000000 (w150D5Charge b)
  | 5 => priceInterval 20000000 (w150D6Charge b)
  | 6 => priceInterval 20000000 (w150D7Charge b)
  | _ => ⟨0, 0⟩

def w150DegreePrices : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∀ b ∈ MeshSide.shared.components,
    (w150DegreeIntervals b n).Contains (∫ x : Fin n → ℝ in sortedSlice small150.exponent n,
      witness150Tables.function witness150Grid witness150Grid b (.composite (n+1) (DS5Plan.closeSlice x)) /
        ∏ i, DS5Plan.closeSlice x i)

theorem w150Mean (hPrice : w150DegreePrices) {b : Component} (hb : b ∈ MeshSide.shared.components) :
    (sumSix (witness150PrimeInterval b) (w150DegreeIntervals b)).Contains
      (typeMean small150.exponent (witness150Tables.function witness150Grid witness150Grid b)) := by
  refine typeMean_of_six small150_range _ _ _ (witness150PrimeInterval_sound hb) ?_
  intro n hn h6
  exact hPrice n hn h6 b hb

theorem small150_means_of_degree_prices (h : w150DegreePrices) : small150Means := by
  intro b
  have hb : b ∈ MeshSide.shared.components := by
    cases b with
    | rough => decide
    | score i => cases i <;> decide
    | residual i => cases i <;> decide
  have hMean := w150Mean h hb
  have hl : (witness150Intervals b).low ≤ (sumSix (witness150PrimeInterval b) (w150DegreeIntervals b)).low := by
    cases b with
    | rough => norm_num [witness150Intervals, sumSix, degreeIndices, witness150PrimeInterval, witness150PrimeLanes, w150DegreeIntervals, priceInterval, massUnit, Lanes.value, Finset.sum_insert, w150D2Charge, w150D3Charge, w150D4Charge, w150D5Charge, w150D6Charge, w150D7Charge]
    | score i => cases i <;> norm_num [witness150Intervals, sumSix, degreeIndices, witness150PrimeInterval, witness150PrimeLanes, w150DegreeIntervals, priceInterval, massUnit, Lanes.value, Finset.sum_insert, w150D2Charge, w150D3Charge, w150D4Charge, w150D5Charge, w150D6Charge, w150D7Charge]
    | residual i => cases i <;> norm_num [witness150Intervals, sumSix, degreeIndices, witness150PrimeInterval, witness150PrimeLanes, w150DegreeIntervals, priceInterval, massUnit, Lanes.value, Finset.sum_insert, w150D2Charge, w150D3Charge, w150D4Charge, w150D5Charge, w150D6Charge, w150D7Charge]
  have hh : (sumSix (witness150PrimeInterval b) (w150DegreeIntervals b)).high ≤ (witness150Intervals b).high := by
    cases b with
    | rough => norm_num [witness150Intervals, sumSix, degreeIndices, witness150PrimeInterval, witness150PrimeLanes, w150DegreeIntervals, priceInterval, massUnit, Lanes.value, Finset.sum_insert, w150D2Charge, w150D3Charge, w150D4Charge, w150D5Charge, w150D6Charge, w150D7Charge]
    | score i => cases i <;> norm_num [witness150Intervals, sumSix, degreeIndices, witness150PrimeInterval, witness150PrimeLanes, w150DegreeIntervals, priceInterval, massUnit, Lanes.value, Finset.sum_insert, w150D2Charge, w150D3Charge, w150D4Charge, w150D5Charge, w150D6Charge, w150D7Charge]
    | residual i => cases i <;> norm_num [witness150Intervals, sumSix, degreeIndices, witness150PrimeInterval, witness150PrimeLanes, w150DegreeIntervals, priceInterval, massUnit, Lanes.value, Finset.sum_insert, w150D2Charge, w150D3Charge, w150D4Charge, w150D5Charge, w150D6Charge, w150D7Charge]
  exact ⟨hl.trans hMean.1, hMean.2.trans hh⟩

def small150DegreePeaks : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 7 → ∀ u : Fin k → ℝ, witness150Grid.openType (.composite k u) →
    witness150Tables.function witness150Grid witness150Grid (.residual .fifth) (.composite k u) ≤ (small150.peak : ℝ)

theorem small150_terminal_of_degree_peaks (hPeak : small150DegreePeaks) :
    small150.state.terminalBound small150.terminalSlot small150.peak
    small150.leftGrid.openType small150.rightGrid.openType := by
  change ∀ x, witness150Grid.openType x → witness150Tables.function witness150Grid witness150Grid (.residual .fifth) x ≤ (small150.peak : ℝ)
  apply openType_bound_from_degrees witness150Grid_valid small150_range
  · have h := witness150PrimeInterval_sound (b := .residual .fifth) (by decide)
    exact h.2.trans (by norm_num [witness150PrimeInterval, witness150PrimeLanes, Lanes.value, small150, fiveWitness])
  · exact hPeak

end

end Goldbach.DS7.Finite
