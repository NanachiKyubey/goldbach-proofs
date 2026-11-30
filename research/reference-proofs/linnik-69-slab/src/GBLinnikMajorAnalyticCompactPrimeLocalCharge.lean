import GBLinnikMajorAnalyticCompactPrimeLocal
import GBLinnikMajorAnalyticCompactNormalization

open MeasureTheory Filter
namespace GBLinnikMajorAnalyticCompactPrimeLocalCharge
open GBLinnikMajorAnalyticCompactOddError GBLinnikMajorAnalyticCompactTwins
open GBLinnikMajorAnalyticCompactPrimePower (oddPrime)
open GBLinnikMajorAnalyticCompactPrimeLocal
open GBLinnikMajorAnalyticWindow
noncomputable section

/-- On very short q=1,2 arcs, the local prime-power cost is proportional
to √(arc measure), rather than overcharging whole-circle Parseval. -/
theorem charge_local {N : ℕ} (hN : 4≤N)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ} (hR : μ.real Set.univ≤R)
    (M : ℝ→ℂ) {A : ℝ}
    (hI : Integrable (fun β => ‖oddLambda N β-M β‖^2) μ)
    (hAna : √(∫ β, ‖oddLambda N β-M β‖^2 ∂μ)≤A) :
    √((∫ β, ‖oddPrime N β-M β‖^2 ∂μ)/((3/4:ℝ)*N)) ≤
      (A+√R*(3*Real.log (N:ℝ)*√(N:ℝ)))/√((3/4:ℝ)*N) := by
  let f (β : ℝ) : ℝ := ‖oddLambda N β-M β‖
  let g (β : ℝ) : ℝ := ‖oddPrimeError N β‖
  let h (β : ℝ) : ℝ := ‖oddPrime N β-M β‖
  let C : ℝ := 3*Real.log (N:ℝ)*√(N:ℝ)
  have hG : Continuous (oddPrimeError N) := by
    unfold oddPrimeError
    apply continuous_finsetSum
    intro n _
    have hw : Continuous (GBLinnikFourier.wave (n:ℤ)) := by unfold GBLinnikFourier.wave; fun_prop
    exact continuous_const.mul hw
  have hC : 0≤C := by
    unfold C
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) (Real.log_nonneg hN1)) (Real.sqrt_nonneg _)
  have hGBound (β : ℝ) : (g β)^2≤C^2 := pow_le_pow_left₀ (norm_nonneg _) (pointwise_odd_pp hN β) 2
  have hGI : Integrable (fun β => (g β)^2) μ := by
    apply (integrable_const (C^2)).mono' ((hG.norm.pow 2).aestronglyMeasurable)
    filter_upwards [] with β
    change ‖(g β)^2‖≤C^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hGBound β
  have ff : AEStronglyMeasurable f μ := by
    have hF := Real.continuous_sqrt.comp_aestronglyMeasurable hI.aestronglyMeasurable
    simpa only [Function.comp_apply,Real.sqrt_sq (norm_nonneg _)] using hF
  have hfm := (memLp_two_iff_integrable_sq_norm ff).2 (by
    simp only [f,Real.norm_of_nonneg (norm_nonneg _)]
    exact hI)
  have hgm := (memLp_two_iff_integrable_sq_norm ((hG.norm).aestronglyMeasurable (μ:=μ))).2
    (by simpa only [g,Real.norm_of_nonneg (norm_nonneg _)] using hGI)
  have hT := l2_add_le (μ:=μ) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hfm hgm
  have hSum : Integrable (fun β => (f β+g β)^2) μ := by
    have hh := hfm.add hgm
    have hh' : ∀ β, 0≤f β+g β := fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa only [Pi.add_apply,f,g,Real.norm_of_nonneg (hh' _)] using
      (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hPoint (β : ℝ) : h β≤f β+g β := by
    have he := odd_error_identity N β
    have hE : oddPrime N β-M β = (oddLambda N β-M β)-oddPrimeError N β := by rw [← he]; ring
    unfold h f g
    rw [hE]
    exact norm_sub_le _ _
  have hh : l2 μ h ≤ l2 μ (fun β => f β+g β) := by
    unfold l2
    apply Real.sqrt_le_sqrt
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hSum (ae_of_all _ fun β =>
      pow_le_pow_left₀ (norm_nonneg _) (hPoint β) 2)
  have hp : l2 μ g≤√R*C := by
    unfold l2
    rw [← Real.sqrt_sq hC,← Real.sqrt_mul (measureReal_nonneg.trans hR)]
    apply Real.sqrt_le_sqrt
    have hA := integral_mono hGI (integrable_const (C^2)) hGBound
    rw [integral_const,smul_eq_mul] at hA
    exact hA.trans (mul_le_mul_of_nonneg_right hR (sq_nonneg _))
  rw [Real.sqrt_div (integral_nonneg (fun _ => sq_nonneg _))]
  exact div_le_div_of_nonneg_right (hh.trans (hT.trans (add_le_add hAna hp))) (Real.sqrt_nonneg _)

end
end GBLinnikMajorAnalyticCompactPrimeLocalCharge
#print axioms GBLinnikMajorAnalyticCompactPrimeLocalCharge.charge_local
