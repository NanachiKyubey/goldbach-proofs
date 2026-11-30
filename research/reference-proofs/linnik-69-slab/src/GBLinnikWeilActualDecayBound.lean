import GBLinnikWeilActualDecayFourier

open MeasureTheory Set
open scoped FourierTransform
namespace GBLinnikWeilActualDecay
open Real GBLinnikWeilWeightedRow
noncomputable section

private theorem uniform_cos_integral (f : ℝ → ℝ) (hf : Continuous f) {V : ℝ} (hv : 0 < V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ,
      ‖∫ u in (0:ℝ)..V, f u*cos (r*u)‖ ≤ A := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hf.norm.continuousOn (K := Icc (0:ℝ) V)
  refine ⟨max 0 B*V,by positivity,?_⟩
  intro r
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := V) (C := max 0 B)
    (f := fun u => f u*cos (r*u)) (by
      intro x hx
      have hx' : x ∈ Icc 0 V := by
        rw [← uIcc_of_le hv.le]
        exact uIoc_subset_uIcc hx
      have hle : ‖f x‖ ≤ max 0 B := (hB ⟨x,hx',rfl⟩).trans (le_max_right ..)
      rw [norm_mul]
      calc
        _ ≤ ‖f x‖*1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg _)
        _ ≤ _ := by simpa using hle)
  simpa [abs_of_pos hv] using h

theorem kernel_continuous (a V τ : ℝ) : Continuous (kernel a τ (W V)) := by
  have h : Continuous (𝓕 (fun u => (rexp (a*|u|):ℂ)*W V u)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (amplified_integrable a V)
  exact h.comp ((continuous_id.sub continuous_const).div_const _)

/-- The actual amplified kernel decays like (1+t²)^(-1); shift is absorbed
exactly, so the statement can feed the established log-integrability lemma. -/
theorem shifted_decay (a V τ : ℝ) (hv : 0 < V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖kernel a τ (W V) t‖ ≤ C*(1+t^2)⁻¹ := by
  obtain ⟨A,hA,hAt⟩ := uniform_cos_integral (g a V) (g_continuous a V) hv
  obtain ⟨B,hB,hBt⟩ := uniform_cos_integral (g2 a V) (g2_continuous a V) hv
  let D : ℝ := max (4*A) (4*(|a|+B))
  let S : ℝ := 2+2*τ^2
  have hD : 0 ≤ D := (show 0 ≤ 4*A by positivity).trans (le_max_left ..)
  have hS : 0 ≤ S := by unfold S; positivity
  refine ⟨D*S, mul_nonneg hD hS,?_⟩
  intro t
  let r := t-τ
  have hshift : 1+t^2 ≤ S*(1+r^2) := by
    have ht : t^2 ≤ 2*r^2+2*τ^2 := by
      have hsq := sq_nonneg (r-τ)
      have he : t = r+τ := by unfold r; ring
      rw [he]
      nlinarith only [hsq]
    unfold S
    nlinarith [sq_nonneg r, sq_nonneg τ, mul_nonneg (sq_nonneg τ) (sq_nonneg r)]
  have hsmall : ‖kernel a τ (W V) t‖ ≤ 2*A := by
    rw [kernel_formula a V τ t hv,Complex.norm_real,norm_mul]
    norm_num
    simpa [Real.norm_eq_abs] using hAt r
  have hbig (hr : r ≠ 0) : ‖kernel a τ (W V) t‖ ≤ 2*(|a|+B)/r^2 := by
    rw [kernel_formula a V τ t hv,Complex.norm_real, two_IBP a V r hv hr, norm_mul,
      norm_div, Real.norm_of_nonneg (sq_nonneg r)]
    have h := (norm_add_le a (∫ u in (0:ℝ)..V, g2 a V u*cos (r*u))).trans
      (add_le_add_right (hBt r) ‖a‖)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)/r^2 by positivity)
    simpa only [Real.norm_eq_abs, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
      div_mul_eq_mul_div] using h'
  have hd : ‖kernel a τ (W V) t‖*(1+r^2) ≤ D := by
    by_cases hr : r^2 ≤ 1
    · have hh := mul_le_mul hsmall (show 1+r^2 ≤ 2 by linarith) (by positivity) (by positivity)
      exact (hh.trans_eq (by ring : 2*A*2 = 4*A)).trans (le_max_left ..)
    · have hr' : r ≠ 0 := by intro he; simp [he] at hr
      have hpos : 0 < r^2 := sq_pos_of_ne_zero hr'
      have hh := (le_div_iff₀ hpos).mp (hbig hr')
      have hl := mul_le_mul_of_nonneg_left (show 1+r^2 ≤ 2*r^2 by linarith) (norm_nonneg (kernel a τ (W V) t))
      have hle : ‖kernel a τ (W V) t‖*(1+r^2) ≤ 4*(|a|+B) := by nlinarith only [hh,hl]
      exact hle.trans (le_max_right ..)
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1+t^2)).2
  refine (mul_le_mul_of_nonneg_left hshift (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hd hS).trans_eq (mul_comm _ _)

theorem shifted_integrable (a V τ : ℝ) (hv : 0 < V) : Integrable (kernel a τ (W V)) := by
  obtain ⟨C,hC,h⟩ := shifted_decay a V τ hv
  refine (integrable_inv_one_add_sq.const_mul C).mono (kernel_continuous a V τ).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => (h t).trans (le_abs_self _)

theorem shifted_log_integrable (a V τ σ c : ℝ) (hv : 0 < V) (hc : 0 < c) :
    Integrable (fun t => ‖kernel a τ (W V) t‖ * GBLinnikWeilDigammaPair.B σ c t) := by
  obtain ⟨C,hC,h⟩ := shifted_decay a V τ hv
  exact GBLinnikWeilLogIntegrable.log_integrable _ (kernel_continuous a V τ).aestronglyMeasurable
    σ c C hc hC h

#print axioms shifted_decay
#print axioms shifted_integrable
#print axioms shifted_log_integrable
end
end GBLinnikWeilActualDecay
