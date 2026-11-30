import GBLinnikWeilActualVarianceJensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory Set
namespace GBLinnikWeilSmallShift
open Real GBLinnikWeilActualArchimedean GBLinnikMinorPoisson
noncomputable section

theorem eta_core_mass (V : ℝ) (hv : 0 < V) :
    (8/9:ℝ) ≤ ∫ t in Set.Icc (-(3*π/V)) (3*π/V), η V 0 t := by
  let S := 3*π/V
  let s := Set.Icc (-S) S
  have hS : 0 < S := by unfold S; positivity
  have hs : MeasurableSet s := measurableSet_Icc
  have hi := eta_integrable V 0 hv
  have hi2 := eta_moment_integrable V hv 2 (by decide)
  have ht : (∫ x in sᶜ, S^2*η V 0 x) ≤ ∫ x in sᶜ, x^2*η V 0 x := by
    apply setIntegral_mono_on (hi.const_mul _).integrableOn hi2.integrableOn hs.compl
    intro x hx
    have he : S ≤ |x| := by
      apply le_of_not_gt
      intro hh
      exact hx (abs_le.mp hh.le)
    have h := pow_le_pow_left₀ hS.le he 2
    rw [sq_abs] at h
    exact mul_le_mul_of_nonneg_right h (eta_nonneg V 0 x hv)
  have hTb : (∫ x in sᶜ, x^2*η V 0 x) ≤ ∫ x, x^2*η V 0 x :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg x) (eta_nonneg V 0 x hv)) hi2
  rw [integral_const_mul] at ht
  rw [eta_second_moment V hv] at hTb
  have hb : (∫ x in sᶜ, η V 0 x) ≤ (π/V)^2/S^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hS)).2
    exact (mul_comm _ _).le.trans (ht.trans hTb)
  have he : (π/V)^2/S^2 = (1/9:ℝ) := by
    unfold S
    have hp := pi_ne_zero
    have hV := hv.ne'
    field_simp
    ring
  rw [he] at hb
  have hm := integral_add_compl hs hi
  rw [eta_mass V 0 hv] at hm
  change (8/9:ℝ) ≤ ∫ t in s, η V 0 t
  linarith only [hb,hm]

/-- The real width-two Poisson density used on the principal branch. -/
def principalρ (t : ℝ) : ℝ := 2/(π*(4+t^2))

theorem principalρ_nonneg (t : ℝ) : 0 ≤ principalρ t := by unfold principalρ; positivity

theorem principalρ_continuous : Continuous principalρ := by
  unfold principalρ
  exact continuous_const.div (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
    (fun t => mul_ne_zero pi_ne_zero (show (4:ℝ)+t^2 ≠ 0 by positivity))

theorem principalρ_integrable : Integrable principalρ := by
  have h := (poisson_integrable 2 (by norm_num)).re
  convert h using 1
  funext t
  change principalρ t = (poisson 2 t).re
  change 2/(π*(4+t^2)) = (((2/(π*((2:ℝ)^2+t^2)):ℝ):ℂ)).re
  rw [Complex.ofReal_re]
  norm_num

theorem principal_core_mass : (5/6:ℝ) ≤ ∫ t in Set.Icc (-8:ℝ) 8, principalρ t := by
  have he : principalρ = fun t => (1/(2*π))*((1+(t/2)^2)⁻¹) := by
    funext t
    unfold principalρ
    have hp := pi_ne_zero
    have ht : 0 < (4:ℝ)+t^2 := by positivity
    have ht' : 0 < 1+(t/2)^2 := by positivity
    field_simp
    ring
  rw [he,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have h' : (∫ x in (-8:ℝ)..8, (1+(x/2)^2)⁻¹) =
      2*(∫ x in (-4:ℝ)..4, (1+x^2)⁻¹) := by
    have h := intervalIntegral.integral_comp_mul_left (fun t : ℝ => (1+t^2)⁻¹)
      (a:=(-8:ℝ)) (b:=(8:ℝ)) (c:=(1/2:ℝ)) (by norm_num)
    norm_num [div_eq_mul_inv,mul_comm,smul_eq_mul] at h ⊢
    exact h
  rw [h',integral_inv_one_add_sq,Real.arctan_neg]
  have hArc : (5/12:ℝ)*π ≤ Real.arctan 4 := by
    have hfour : Real.arctan ((4:ℝ)⁻¹) = π/2-Real.arctan 4 :=
      Real.arctan_inv_of_pos (by norm_num)
    have hh := Real.arctan_le_self (show 0 ≤ (4:ℝ)⁻¹ by positivity)
    have hpi : 3 < π := Real.pi_gt_three
    rw [hfour] at hh
    linarith only [hh,hpi]
  have hπ := pi_pos
  have hcalc : (1/(2*π))*(2*(Real.arctan 4 - -Real.arctan 4)) =
      (2*Real.arctan 4)/π := by field_simp; ring
  rw [hcalc]
  exact (le_div_iff₀ hπ).2 (by linarith only [hArc])

#print axioms eta_core_mass
#print axioms principal_core_mass
end
end GBLinnikWeilSmallShift
