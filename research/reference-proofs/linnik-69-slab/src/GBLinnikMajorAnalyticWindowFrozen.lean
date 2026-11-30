import GBLinnikMajorAnalyticAmplitude

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticWindowFrozen
open GBLinnikMajorAnalyticBochnerKernel GBLinnikMajorAnalyticWindow

noncomputable def phase (γ x : ℝ) : ℂ := Complex.exp ((γ*x:ℝ)*(Complex.I:ℂ))

theorem phase_norm (γ x : ℝ) : ‖phase γ x‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem phase_add (γ x y : ℝ) : phase γ (x+y) = phase γ x * phase γ y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem weighted_power {ι : Type*} (s : Finset ι) (freq : ι → ℝ) (c : ι → ℂ) (a x : ℝ) :
    ‖∑ i ∈ s, c i * expKernel (a/2) (freq i) x‖^2 =
      Real.exp (-a*|x|) * ‖∑ i ∈ s, c i * phase (freq i) x‖^2 := by
  have h (i : ι) : c i * expKernel (a/2) (freq i) x =
      Complex.exp ((-(a/2)*|x|:ℝ):ℂ) * (c i * phase (freq i) x) := by
    unfold expKernel phase
    rw [Complex.exp_add]
    ring
  simp_rw [h, ← Finset.mul_sum, norm_mul, mul_pow, Complex.norm_exp, Complex.ofReal_re,
    ← Real.exp_nat_mul]
  norm_num
  ring_nf
  simp

theorem weighted_power_integrable {ι : Type*} (s : Finset ι) (freq : ι → ℝ) (c : ι → ℂ)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => ‖∑ i ∈ s, c i * expKernel (a/2) (freq i) x‖^2) := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-a*|x|)) := by
    have h := (expKernel_integrable a 0 ha).norm
    simpa [expKernel, Complex.norm_exp] using h
  have hCont : Continuous (fun x : ℝ => ‖∑ i ∈ s, c i * expKernel (a/2) (freq i) x‖^2) := by
    unfold expKernel
    fun_prop
  refine (h0.mul_const ((∑ i ∈ s, ‖c i‖)^2)).mono' hCont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), weighted_power]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.exp_pos _).le
  exact (norm_sum_le s _).trans_eq (by simp_rw [norm_mul,phase_norm,mul_one])

/-- Translation-invariant finite frozen-mode L² bound on a centered interval. -/
theorem centered_frozen {ι : Type*} (s : Finset ι) (freq : ι → ℝ) (c : ι → ℂ)
    {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) (B : ℝ)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 2*a/(a^2+(freq i-freq j)^2)) ≤ B) :
    (∫ x in (-r)..r, ‖∑ i ∈ s, c i * phase (freq i) x‖^2) ≤
      Real.exp (a*r) * (B* ∑ i ∈ s, ‖c i‖^2) := by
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
    {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) (t B : ℝ)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 2*a/(a^2+(freq i-freq j)^2)) ≤ B) :
    (∫ x in (t-r)..(t+r), ‖∑ i ∈ s, c i * phase (freq i) x‖^2) ≤
      Real.exp (a*r) * (B* ∑ i ∈ s, ‖c i‖^2) := by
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

end GBLinnikMajorAnalyticWindowFrozen

#print axioms GBLinnikMajorAnalyticWindowFrozen.translated_frozen
