import GBLinnikMajorAnalyticContourExhaust
import GBLinnikWeilDecompAssembly

open Complex Filter Set
open scoped Topology
namespace GBLinnikMajorAnalyticContourArch
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikWeilDigammaActual GBLinnikWeilDigammaPair GBLinnikWeilDigammaBound
open GBLinnikWeilRightDecomp

noncomputable section

lemma digamma_growth {z : ℂ} (hz : (1/8:ℝ)≤z.re) :
    ‖digamma z‖ ≤ (36+‖digamma (1:ℂ)‖)*(1+‖z‖) := by
  have hz' : 0<z.re := by linarith
  have hs := summable_coeff_norm z hz'
  have hh : ∑' n, ‖coeff z n‖ ≤ 9*(1+Real.log (‖z-1‖+2))+8 := by
    apply le_of_tendsto hs.hasSum.tendsto_sum_nat
    refine Eventually.of_forall fun n => ?_
    have hv := partial_sum_log_norm_bound z (c:=1/8) (by norm_num) (by norm_num) hz n
    norm_num at hv
    exact hv
  have h1 := norm_tsum_le_tsum_norm hs
  rw [coeff_sum z hz'] at h1
  have hlog := Real.log_le_sub_one_of_pos (show 0<‖z-1‖+2 by positivity)
  have hnorm : ‖z-1‖ ≤ ‖z‖+1 := by simpa using norm_sub_le z 1
  have hb : ‖digamma z‖ ≤ ‖digamma z-digamma 1‖+‖digamma (1:ℂ)‖ :=
    norm_le_norm_sub_add _ _
  nlinarith only [hb,h1,hh,hlog,hnorm,norm_nonneg z,norm_nonneg (digamma (1:ℂ)),
    mul_nonneg (norm_nonneg z) (norm_nonneg (digamma (1:ℂ)))]

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma log_deriv_normalized_nonzero (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0<s.re) (hC : χ.completedLFunction s ≠ 0) :
    logDeriv (completion χ) s =
      Complex.log (q:ℂ)/2 + logDeriv χ.gammaFactor s + logDeriv χ.LFunction s := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hPowD : DifferentiableAt ℂ (fun z : ℂ => (q:ℂ)^(z/2)) s :=
    (differentiableAt_id.div_const (2:ℂ)).const_cpow (Or.inl hq)
  have hpN : (q:ℂ)^(s/2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hq)
  unfold completion
  rw [logDeriv_fun_mul s hpN hC hPowD ((DirichletCharacter.differentiable_completedLFunction hχ) s)]
  have hPow : logDeriv (fun z : ℂ => (q:ℂ)^(z/2)) s = Complex.log (q:ℂ)/2 := by
    have hd : DifferentiableAt ℂ (fun z : ℂ => z/2) s := differentiableAt_id.div_const _
    rw [logDeriv_apply, Complex.deriv_const_cpow hd,
      deriv_div_const, deriv_id'', mul_div_cancel_right₀ _ hpN]
    ring
  have hEq : χ.LFunction =ᶠ[𝓝 s] (fun z => χ.completedLFunction z / χ.gammaFactor z) := by
    have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hmem] with z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    exact χ.LFunction_eq_completed_div_gammaFactor z (Or.inl hz0)
  have hh := (logDeriv_congr_nhds hEq).eq_of_nhds
  rw [logDeriv_fun_div s hC (GBLinnikWeilRightDecomp.gamma_nonzero χ hs)
    ((DirichletCharacter.differentiable_completedLFunction hχ) s) (gamma_differentiable χ hs)] at hh
  rw [hPow,hh]
  ring

/-- An elementary polynomial full complex norm bound for the Archimedean
correction on the needed positive-real-part strip. -/
lemma gammaFactor_growth {s : ℂ} (hs : (1/4:ℝ)≤s.re) :
    ‖logDeriv χ.gammaFactor s‖ ≤
      (‖Complex.log (Real.pi:ℂ)‖ + 36 + ‖digamma (1:ℂ)‖)*(1+‖s‖) := by
  classical
  let P : ℂ := if χ.Even then 0 else 1
  have hp : 0≤P.re ∧ ‖P‖≤1 := by unfold P; split_ifs <;> norm_num
  let u := (s+P)/2
  have hu : (1/8:ℝ)≤u.re := by
    dsimp [u]
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,div_ofReal_re,add_re]
    linarith [hp.1]
  have hN : ‖u‖≤(‖s‖+1)/2 := by
    unfold u
    rw [norm_div, norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (by linarith [hp.2])) (by norm_num)
  have hd := digamma_growth hu
  have hD := mul_le_mul_of_nonneg_left (show 1+‖u‖ ≤ (3/2:ℝ)*(1+‖s‖) by linarith [norm_nonneg s])
    (show 0≤36+‖digamma (1:ℂ)‖ by positivity)
  rw [logDeriv_gammaFactor_eq_digamma (GBLinnikWeilRightDecomp.gamma_nonzero χ (by linarith))]
  change ‖(-Complex.log (Real.pi:ℂ)+digamma u)/2‖ ≤ _
  rw [norm_div,norm_ofNat]
  have ht := norm_add_le (-Complex.log (Real.pi:ℂ)) (digamma u)
  rw [norm_neg] at ht
  nlinarith only [hD,hd,ht,norm_nonneg (Complex.log (Real.pi:ℂ)),
    mul_nonneg (norm_nonneg (Complex.log (Real.pi:ℂ))) (norm_nonneg s),
    mul_nonneg (show 0≤36+‖digamma (1:ℂ)‖ by positivity) (show 0≤1+‖s‖ by positivity)]

end
end GBLinnikMajorAnalyticContourArch
#print axioms GBLinnikMajorAnalyticContourArch.gammaFactor_growth
