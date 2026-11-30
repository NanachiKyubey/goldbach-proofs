import GBLinnikWeilActualArchimedean

open MeasureTheory
open scoped FourierTransform
namespace GBLinnikWeilActualArchimedean
open Real GBLinnikWeilActualDecay GBLinnikWeilPrimePenaltyBound
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
noncomputable section

/-- The verifier's clipped logarithm, with an explicit floor on log Y. -/
def scriptRhs (u c V p logYlo t : ℝ) : ℝ :=
  1/2 + max 0 (Real.log (u*c)+p-Real.log (2*π)+Real.log (t^2+(π/V)^2+9/4)/2)/logYlo

theorem script_normalize {Q u c Y Y₀ V p t Z : ℝ}
    (hQ : 0 < Q) (hu : 0 < u) (hc : 0 < c)
    (hY : 1 < Y) (hY₀ : 0 < Y₀) (hYY : Y₀ ≤ Real.log Y)
    (hQY : Q ≤ u*c*Real.sqrt Y)
    (hZ : Z ≤ Real.log (Q/(2*π))+p+Real.log (t^2+(π/V)^2+9/4)/2) :
    Z/Real.log Y ≤ scriptRhs u c V p Y₀ t := by
  have hY' : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := hY₀.trans_le hYY
  have hπ : (2*π:ℝ) ≠ 0 := by positivity
  have hL := Real.log_le_log hQ hQY
  rw [Real.log_mul (mul_ne_zero hu.ne' hc.ne') (Real.sqrt_ne_zero'.mpr hY'),
    Real.log_sqrt hY'.le] at hL
  rw [Real.log_div hQ.ne' hπ] at hZ
  let C := Real.log (u*c)+p-Real.log (2*π)+Real.log (t^2+(π/V)^2+9/4)/2
  have hC : Z ≤ Real.log Y/2 + C := by unfold C; linarith only [hL,hZ]
  have hh : Z ≤ Real.log Y/2 + max 0 C := hC.trans
    (add_le_add_right (le_max_right 0 C) _)
  have hi := div_le_div_of_nonneg_right hh hlogY.le
  rw [add_div, show Real.log Y/2/Real.log Y = 1/2 by field_simp [hlogY.ne']] at hi
  exact hi.trans (add_le_add_right
    (div_le_div_of_nonneg_left (le_max_left 0 C) hY₀ hYY) _)

/-- Exact source of the remaining analytic side condition is the second-moment
Jensen estimate, not another explicit formula premise. -/
theorem actual_script_rhs_of_moment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (u c Y Y₀ V p τ : ℝ) (hu : 0 < u) (hc : 0 < c)
    (hY : 1 < Y) (hY₀ : 0 < Y₀) (hYY : Y₀ ≤ Real.log Y)
    (hQY : (q:ℝ) ≤ u*c*Real.sqrt Y) (hv : 0 < V)
    (hP : P V ≤ p)
    (hM : (∫ t, η V τ t*L t) ≤ Real.log (τ^2+(π/V)^2+9/4)/2) :
    (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val : ℂ) *
      𝓕 (W V) ((r.val.im-τ)/(2*π))).re / Real.log Y ≤
      scriptRhs u c V p Y₀ τ := by
  have hQ : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply script_normalize hQ hu hc hY hY₀ hYY hQY
  have h := zero_sum_raw_log_bound χ hχ hp hGRH V τ hv
  linarith only [h,hP,hM]

#print axioms actual_script_rhs_of_moment
end
end GBLinnikWeilActualArchimedean
