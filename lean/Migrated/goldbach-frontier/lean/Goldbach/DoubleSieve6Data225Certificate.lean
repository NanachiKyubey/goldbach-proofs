import Goldbach.DoubleSieve6Data225DegreeChargeD2
import Goldbach.DoubleSieve6Data225DegreeChargeD3
import Goldbach.DoubleSieve6Data225DegreeChargeD4
import Goldbach.DoubleSieve6Data225DegreeChargeD5
import Goldbach.DoubleSieve6Data225DegreeChargeD6
import Goldbach.DoubleSieve6Data225DegreeChargeD7
import Goldbach.DoubleSieve6Data225Finish

/-! The compact225 certificate at `29/225`, with the exact X2 margin. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory
open scoped Classical

noncomputable section

private theorem priceD2 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD2 b)).Contains
      (∫ x : Fin 1 → ℝ in sortedSlice compact225.exponent 1,
        compactFunction b (.composite 2 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD2 (by decide) (by norm_num [compact225])
    compactPacketsD2_checked compactPacketsD2_signatures compactPacketsD2_rules
    compactPacketsD2_volume compactPacketsD2_root b (compactDegreePriceD2 b)
    (compactDegreePriceD2_left b) (compactDegreePriceD2_right b)

private theorem peakD2 (u : Fin 2 → ℝ) (h : compactGrid.openType (.composite 2 u)) :
    compactFunction .residual3 (.composite 2 u) ≤ 6 :=
  compactDegree_peak compactPacketsD2 (by decide) (by norm_num [compact225])
    compactPacketsD2_checked compactPacketsD2_signatures compactPacketsD2_rules
    compactPacketsD2_volume compactPacketsD2_root compactDegreePeaksD2 h

private theorem priceD3 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD3 b)).Contains
      (∫ x : Fin 2 → ℝ in sortedSlice compact225.exponent 2,
        compactFunction b (.composite 3 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD3 (by decide) (by norm_num [compact225])
    compactPacketsD3_checked compactPacketsD3_signatures compactPacketsD3_rules
    compactPacketsD3_volume compactPacketsD3_root b (compactDegreePriceD3 b)
    (compactDegreePriceD3_left b) (compactDegreePriceD3_right b)

private theorem peakD3 (u : Fin 3 → ℝ) (h : compactGrid.openType (.composite 3 u)) :
    compactFunction .residual3 (.composite 3 u) ≤ 6 :=
  compactDegree_peak compactPacketsD3 (by decide) (by norm_num [compact225])
    compactPacketsD3_checked compactPacketsD3_signatures compactPacketsD3_rules
    compactPacketsD3_volume compactPacketsD3_root compactDegreePeaksD3 h

private theorem priceD4 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD4 b)).Contains
      (∫ x : Fin 3 → ℝ in sortedSlice compact225.exponent 3,
        compactFunction b (.composite 4 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD4 (by decide) (by norm_num [compact225])
    compactPacketsD4_checked compactPacketsD4_signatures compactPacketsD4_rules
    compactPacketsD4_volume compactPacketsD4_root b (compactDegreePriceD4 b)
    (compactDegreePriceD4_left b) (compactDegreePriceD4_right b)

private theorem peakD4 (u : Fin 4 → ℝ) (h : compactGrid.openType (.composite 4 u)) :
    compactFunction .residual3 (.composite 4 u) ≤ 6 :=
  compactDegree_peak compactPacketsD4 (by decide) (by norm_num [compact225])
    compactPacketsD4_checked compactPacketsD4_signatures compactPacketsD4_rules
    compactPacketsD4_volume compactPacketsD4_root compactDegreePeaksD4 h

private theorem priceD5 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD5 b)).Contains
      (∫ x : Fin 4 → ℝ in sortedSlice compact225.exponent 4,
        compactFunction b (.composite 5 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD5 (by decide) (by norm_num [compact225])
    compactPacketsD5_checked compactPacketsD5_signatures compactPacketsD5_rules
    compactPacketsD5_volume compactPacketsD5_root b (compactDegreePriceD5 b)
    (compactDegreePriceD5_left b) (compactDegreePriceD5_right b)

private theorem peakD5 (u : Fin 5 → ℝ) (h : compactGrid.openType (.composite 5 u)) :
    compactFunction .residual3 (.composite 5 u) ≤ 6 :=
  compactDegree_peak compactPacketsD5 (by decide) (by norm_num [compact225])
    compactPacketsD5_checked compactPacketsD5_signatures compactPacketsD5_rules
    compactPacketsD5_volume compactPacketsD5_root compactDegreePeaksD5 h

private theorem priceD6 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD6 b)).Contains
      (∫ x : Fin 5 → ℝ in sortedSlice compact225.exponent 5,
        compactFunction b (.composite 6 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD6 (by decide) (by norm_num [compact225])
    compactPacketsD6_checked compactPacketsD6_signatures compactPacketsD6_rules
    compactPacketsD6_volume compactPacketsD6_root b (compactDegreePriceD6 b)
    (compactDegreePriceD6_left b) (compactDegreePriceD6_right b)

private theorem peakD6 (u : Fin 6 → ℝ) (h : compactGrid.openType (.composite 6 u)) :
    compactFunction .residual3 (.composite 6 u) ≤ 6 :=
  compactDegree_peak compactPacketsD6 (by decide) (by norm_num [compact225])
    compactPacketsD6_checked compactPacketsD6_signatures compactPacketsD6_rules
    compactPacketsD6_volume compactPacketsD6_root compactDegreePeaksD6 h

private theorem priceD7 (b : CompactComponent) :
    (compactPairInterval (compactDegreePriceD7 b)).Contains
      (∫ x : Fin 6 → ℝ in sortedSlice compact225.exponent 6,
        compactFunction b (.composite 7 (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) :=
  compactDegree_charge compactPacketsD7 (by decide) (by norm_num [compact225])
    compactPacketsD7_checked compactPacketsD7_signatures compactPacketsD7_rules
    compactPacketsD7_volume compactPacketsD7_root b (compactDegreePriceD7 b)
    (compactDegreePriceD7_left b) (compactDegreePriceD7_right b)

private theorem peakD7 (u : Fin 7 → ℝ) (h : compactGrid.openType (.composite 7 u)) :
    compactFunction .residual3 (.composite 7 u) ≤ 6 :=
  compactDegree_peak compactPacketsD7 (by decide) (by norm_num [compact225])
    compactPacketsD7_checked compactPacketsD7_signatures compactPacketsD7_rules
    compactPacketsD7_volume compactPacketsD7_root compactDegreePeaksD7 h

theorem compact225_degree_prices : CompactDegreePrices := by
  intro n h₁ h₂ b
  interval_cases n
  · exact priceD2 b
  · exact priceD3 b
  · exact priceD4 b
  · exact priceD5 b
  · exact priceD6 b
  · exact priceD7 b

theorem compact225_degree_peaks : CompactDegreePeaks := by
  intro k h₁ h₂ u hu
  interval_cases k
  · exact peakD2 u hu
  · exact peakD3 u hu
  · exact peakD4 u hu
  · exact peakD5 u hu
  · exact peakD6 u hu
  · exact peakD7 u hu

theorem compact225_intervals : Compact225Intervals := compact225_intervals_of_degrees compact225_degree_prices

theorem compact225_terminal : compact225.state.terminalBound compact225.terminalSlot compact225.peak
    compact225.leftGrid.openType compact225.rightGrid.openType := compact225_terminal_of_degrees compact225_degree_peaks

theorem compact225_certificate : Certificate compact225 :=
  compact225_certificate_of_checks compact225_intervals compact225_terminal

end
end Goldbach.DS6.Finite
