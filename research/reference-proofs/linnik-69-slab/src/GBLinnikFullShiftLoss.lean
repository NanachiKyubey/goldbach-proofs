import GBLinnikPolyTaylor
import GBLinnikMajorIntegrated

namespace GBLinnikFullShiftLoss
open GBLinnikCircle GBLinnikFourier GBLinnikMinor GBLinnikMajor GBLinnikPolyTaylor

theorem exact_polynomial_mean_loss {N L d : ℕ} (hN : 2 < N) (hL : 4 ≤ L)
    {c : ℝ} (hc : 0 ≤ c) (hC : (2 : ℝ)^L ≤ c*N) :
    modelMean N (fun β => 1-(shiftedPolynomial d (shiftSpectrum L β)).re) ≤
      slope d * ((7:ℝ)*Real.pi^2*c^2/(18*((L-2:ℕ):ℝ))) +
      curvature d * ((49:ℝ)*Real.pi^2*c^2/(27*((L-2:ℕ):ℝ)^2)) := by
  let A : ℝ → ℝ := fun β => 1-(shiftSpectrum L β).re
  let B : ℝ → ℝ := fun β => ‖1-shiftSpectrum L β‖^2
  let C : ℝ → ℝ := fun β => 1-(shiftedPolynomial d (shiftSpectrum L β)).re
  let V : ℝ → ℝ := fun β => ‖modelSpectrum N β‖^2
  have hG := shiftSpectrum_cont L
  have hM := modelSpectrum_cont (by omega : 0<N)
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hCi : Continuous (fun β => shiftedPolynomial d (shiftSpectrum L β)) := by unfold shiftedPolynomial; fun_prop
  have hC' : Continuous C := by unfold C; fun_prop
  have hV : Continuous V := by unfold V; fun_prop
  have hi : (∫ β in (0:ℝ)..1, V β*C β) ≤
      ∫ β in (0:ℝ)..1, V β*(slope d*A β+curvature d*B β) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (hV.mul hC').intervalIntegrable 0 1
    · have hh : Continuous (fun β => V β*(slope d*A β+curvature d*B β)) := by fun_prop
      exact hh.intervalIntegrable 0 1
    · intro β _
      have hh := poly_loss (norm_shift L hL β) (shift_disk L hL β) d
      apply mul_le_mul_of_nonneg_left _ (by unfold V; positivity)
      simpa [A,B,C,norm_sub_rev] using hh
  have heq : (fun β => V β*(slope d*A β+curvature d*B β)) =
      (fun β => slope d*(V β*A β)+curvature d*(V β*B β)) := by funext β; ring
  rw [heq, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  · have hd : 0 ≤ ((3:ℝ)*N/8) := by positivity
    change modelMean N C ≤ _
    unfold modelMean
    change (∫ β in (0:ℝ)..1, V β*C β) / ((3:ℝ)*N/8) ≤ _
    calc
      _ ≤ (slope d*(∫ β in (0:ℝ)..1, V β*A β) + curvature d*(∫ β in (0:ℝ)..1, V β*B β)) /
          ((3:ℝ)*N/8) := div_le_div_of_nonneg_right hi hd
      _ = slope d * modelMean N A + curvature d * modelMean N B := by
        unfold modelMean
        change _ = slope d*((∫ β in (0:ℝ)..1, V β*A β)/((3:ℝ)*N/8)) +
          curvature d*((∫ β in (0:ℝ)..1, V β*B β)/((3:ℝ)*N/8))
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (mean_linear hN hL hc hC) (slope_nonneg _))
        (mul_le_mul_of_nonneg_left (mean_quadratic hN hL hc hC) (curvature_nonneg _))
  · exact (continuous_const.mul (hV.mul hA)).intervalIntegrable 0 1
  · exact (continuous_const.mul (hV.mul hB)).intervalIntegrable 0 1

end GBLinnikFullShiftLoss
#print axioms GBLinnikFullShiftLoss.exact_polynomial_mean_loss
