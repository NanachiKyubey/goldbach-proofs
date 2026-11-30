import GBLinnikWeilActualLogBridge

open MeasureTheory Set
namespace GBLinnikWeilActualArchimedean
open Real GBLinnikMinorWeilCos GBLinnikWeilActualDecay GBLinnikWeilFormula
noncomputable section

theorem eta_continuous (V τ : ℝ) (hv : 0 < V) : Continuous (η V τ) := by
  have he : η V τ = fun t => (K 0 τ (Wreal V) t).re /(2*π) := by
    funext t
    rw [K0_eq V τ t hv]
    rfl
  rw [he,actual_K_eq]
  exact (Complex.continuous_re.comp (kernel_continuous 0 V τ)).div_const _

theorem eta_fourth_bound (V t : ℝ) (hv : 0 < V) (ht : 1+2*π/V ≤ |t|) :
    η V 0 t ≤ (16*π/V^3)/(t^4) := by
  have hp := pi_pos
  have hVt : 2*π ≤ V*|t| := by
    have hh : 2*π/V ≤ |t| := by linarith
    simpa only [mul_comm V (|t|)] using (div_le_iff₀ hv).mp hh
  have hVtabs : |V*t| = V*|t| := by rw [abs_mul,abs_of_pos hv]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*π) hVt 2
  rw [← hVtabs,sq_abs] at hsq
  have hpos : 0 < (V*t)^2/2 := by nlinarith only [hsq,sq_pos_of_pos hp]
  have hden : (V*t)^2/2 ≤ (V*t)^2-π^2 := by nlinarith only [hsq]
  have hden' := pow_le_pow_left₀ hpos.le hden 2
  have hbound : ((V*t)^2/2)^2 ≤ (π^2-(V*t)^2)^2 := by
    rw [show π^2-(V*t)^2 = -((V*t)^2-π^2) by ring,neg_sq]
    exact hden'
  have hcos : cos (V*t/2)^2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one (V*t/2)) 2
    simpa only [sq_abs,one_pow] using hh
  have ht1 : V*t ≠ π := by intro he; rw [he] at hsq; nlinarith only [hsq,sq_pos_of_pos hp]
  have ht2 : V*t ≠ -π := by intro he; rw [he,neg_sq] at hsq; nlinarith only [hsq,sq_pos_of_pos hp]
  unfold η
  rw [sub_zero,weilHatWidth_formula V t ht1 ht2]
  have hn : (8*π^2*V)*cos (V*t/2)^2 ≤ 8*π^2*V := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 8*π^2*V)
  have hf := div_le_div₀ (by positivity : 0 ≤ 8*π^2*V) hn (sq_pos_of_pos hpos) hbound
  have hg := div_le_div_of_nonneg_right hf (show 0 ≤ 2*π by positivity)
  refine hg.trans_eq ?_
  have htne : t ≠ 0 := by intro he; rw [he, mul_zero] at hpos; norm_num at hpos
  field_simp <;> norm_num

theorem eta_moment_integrable (V : ℝ) (hv : 0 < V) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun t => (t^k)*η V 0 t) := by
  let R : ℝ := 1+2*π/V
  have hR : 1 ≤ R := le_add_of_nonneg_right (show 0 ≤ 2*π/V by positivity)
  let s : Set ℝ := Icc (-R) R
  let F : ℝ → ℝ := fun t => t^k*η V 0 t
  have hF : Continuous F := (continuous_id.pow k).mul (eta_continuous V 0 hv)
  have hI : IntegrableOn F s := hF.continuousOn.integrableOn_compact isCompact_Icc
  have hO : IntegrableOn F sᶜ := by
    let C := 16*π/V^3
    have hC : 0 ≤ C := by unfold C; positivity
    refine ((integrable_inv_one_add_sq.const_mul (2*C)).integrableOn (s:=sᶜ)).mono'
      hF.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_Icc.compl)]
    apply Filter.Eventually.of_forall
    intro t ht
    have hR' : R < |t| := by
      apply lt_of_not_ge
      intro h
      exact ht (abs_le.mp h)
    have ht1 : 1 ≤ |t| := hR.trans hR'.le
    have ht2 : 1 ≤ t^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht1 2
      simpa only [sq_abs,one_pow] using h
    have htpos : 0 < t^2 := by linarith
    have hk' : |t|^k ≤ t^2 := by
      simpa only [sq_abs] using pow_le_pow_right₀ ht1 hk
    unfold F
    rw [norm_mul,Real.norm_eq_abs (η _ _ _),abs_of_nonneg (eta_nonneg _ _ _ hv),
      Real.norm_eq_abs,abs_pow]
    have h₁ := mul_le_mul hk' (eta_fourth_bound V t hv hR'.le)
      (eta_nonneg V 0 t hv) (sq_nonneg _)
    have h₂ : t^2*(C/t^4)=C/t^2 := by
      have htne : t ≠ 0 := by intro h; simp [h] at htpos
      field_simp
    change _ ≤ (2*C)*(1+t^2)⁻¹
    refine h₁.trans ?_
    change t^2*(C/t^4) ≤ _
    rw [h₂, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ htpos (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left ht2 hC]
  have h := hI.union hO
  rwa [union_compl_self,integrableOn_univ] at h

#print axioms eta_moment_integrable
end
end GBLinnikWeilActualArchimedean
