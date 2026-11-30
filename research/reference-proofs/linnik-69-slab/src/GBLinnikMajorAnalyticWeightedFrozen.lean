import GBLinnikMajorAnalyticWeightedGram
import GBLinnikMajorAnalyticWindowFrozen

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticWeightedFrozen
open GBLinnikMajorAnalyticBochnerKernel GBLinnikMajorAnalyticWindowFrozen

/-- Lorentzian Gram bound with entry-dependent row bounds. -/
theorem lorentz_energy {ι : Type*} (s : Finset ι) (a : ℝ) (ha : 0 < a)
    (freq : ι → ℝ) (c : ι → ℂ) (B : ι → ℝ)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 2*a/(a^2+(freq i-freq j)^2)) ≤ B i) :
    (∫ x, ‖∑ i ∈ s, c i * expKernel (a/2) (freq i) x‖^2) ≤
      ∑ i ∈ s, B i * ‖c i‖^2 := by
  apply GBLinnikMajorAnalyticWeightedGram.gram_energy (k:=fun i j => 2*a/(a^2+(freq i-freq j)^2))
  · intro i _ j _
    simp_rw [gram_eq]
    exact expKernel_integrable _ _ ha
  · intro i _ j _
    simp_rw [gram_eq]
    rw [expKernel_integral _ _ ha, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  · intro i _ j _
    rw [show (freq j-freq i)^2 = (freq i-freq j)^2 by ring]
  · exact hB

/-- Translation-invariant finite frozen-mode L² bound on a centered interval. -/
theorem centered_frozen {ι : Type*} (s : Finset ι) (freq : ι → ℝ) (c : ι → ℂ)
    {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) (B : ι → ℝ)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 2*a/(a^2+(freq i-freq j)^2)) ≤ B i) :
    (∫ x in (-r)..r, ‖∑ i ∈ s, c i * phase (freq i) x‖^2) ≤
      Real.exp (a*r) * (∑ i ∈ s, B i * ‖c i‖^2) := by
  let f := fun x : ℝ => ‖∑ i ∈ s, c i * phase (freq i) x‖^2
  let g := fun x : ℝ => ‖∑ i ∈ s, c i * expKernel (a/2) (freq i) x‖^2
  have hf : Continuous f := by unfold f phase; fun_prop
  have hg : Integrable g := weighted_power_integrable s freq c ha
  rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  change (∫ x in Set.Ioc (-r) r, f x) ≤ _
  have hfi : IntegrableOn f (Set.Ioc (-r) r) := (hf.intervalIntegrable (-r) r).1
  have hgi : IntegrableOn (fun x => Real.exp (a*r) * g x) (Set.Ioc (-r) r) :=
    (hg.const_mul (Real.exp (a*r))).integrableOn
  calc
    _ ≤ ∫ x in Set.Ioc (-r) r, Real.exp (a*r) * g x := by
      apply setIntegral_mono_on hfi hgi measurableSet_Ioc
      intro x hx
      change f x ≤ Real.exp (a*r) * g x
      unfold g
      rw [weighted_power,← mul_assoc,← Real.exp_add]
      apply le_mul_of_one_le_left (sq_nonneg _)
      apply Real.one_le_exp_iff.mpr
      have ha' : |x| ≤ r := abs_le.mpr ⟨(Set.mem_Ioc.mp hx).1.le, (Set.mem_Ioc.mp hx).2⟩
      nlinarith
    _ ≤ Real.exp (a*r) * (∫ x, g x) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hg (ae_of_all volume fun _ => sq_nonneg _)) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (lorentz_energy s a ha freq c B hB) (Real.exp_pos _).le

theorem translated_frozen {ι : Type*} (s : Finset ι) (freq : ι → ℝ) (c : ι → ℂ)
    {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (B : ι → ℝ)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 2*a/(a^2+(freq i-freq j)^2)) ≤ B i) :
    (∫ x in (t-r)..(t+r), ‖∑ i ∈ s, c i * phase (freq i) x‖^2) ≤
      Real.exp (a*r) * (∑ i ∈ s, B i * ‖c i‖^2) := by
  have h := centered_frozen s freq (fun i => c i * phase (freq i) t) ha hr B hB
  have hphase (i : ι) (x : ℝ) :
      (c i * phase (freq i) t) * phase (freq i) x = c i * phase (freq i) (x+t) := by
    rw [phase_add]
    ring
  simp_rw [hphase,norm_mul,phase_norm,mul_one] at h
  let H := fun x : ℝ => ‖∑ i ∈ s, c i * phase (freq i) x‖^2
  change (∫ x in (-r)..r, H (x+t)) ≤ _ at h
  rw [intervalIntegral.integral_comp_add_right H t] at h
  simpa [sub_eq_add_neg,add_comm] using h

end GBLinnikMajorAnalyticWeightedFrozen
#print axioms GBLinnikMajorAnalyticWeightedFrozen.translated_frozen
