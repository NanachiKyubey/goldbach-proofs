import GBLinnikWeilDigammaPair
import GBLinnikWeilDigammaEuler

open Complex Filter MeasureTheory
open scoped Topology Convolution
namespace GBLinnikWeilDigammaActual
open GBLinnikWeilDigammaPair GBLinnikWeilDigammaBound GBLinnikWeilDigammaEuler

lemma coeff_sum (u : ℂ) (hu : 0 < u.re) :
    (∑' n : ℕ, coeff u n) = digamma u - digamma 1 := by
  have h : Summable (fun n => coeff u n) :=
    summable_norm_iff.mp (summable_coeff_norm u hu)
  have h₁ := (tendsto_euler_digamma hu).sub
      (tendsto_euler_digamma (z := 1) (by norm_num))
  have h₂ := h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique h₂
  apply h₁.congr
  intro n
  simp only [Function.comp_apply]
  rw [show Complex.log (n:ℂ) - (∑ j ∈ Finset.range (n+1), (u+(j:ℂ))⁻¹) -
        (Complex.log (n:ℂ) - (∑ j ∈ Finset.range (n+1), (1+(j:ℂ))⁻¹)) =
        (∑ j ∈ Finset.range (n+1), (1+(j:ℂ))⁻¹) -
        (∑ j ∈ Finset.range (n+1), (u+(j:ℂ))⁻¹) by abel,
      ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold coeff; rw [add_comm (1:ℂ), add_comm u]

lemma total_eq (σ t : ℝ) (hσ : 0 < σ) :
    total σ t = (digamma (z σ t)).re - ((digamma (1:ℂ)).re : ℂ) := by
  unfold total
  rw [coeff_sum _ (by rw [z_re]; positivity), Complex.sub_re, Complex.ofReal_sub]

lemma coeff_integrable (σ c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (hσ : c ≤ σ/2)
    (J : ℝ → ℂ) (hJ : Integrable J)
    (hlog : Integrable (fun t => ‖J t‖ * B σ c t)) (n : ℕ) :
    Integrable (fun t => J t * ((coeff (z σ t) n).re : ℂ)) := by
  have hcont : Continuous (fun t => ((coeff (z σ t) n).re : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    apply Complex.continuous_re.comp
    unfold coeff
    refine continuous_const.sub (Continuous.inv₀ ?_ ?_)
    · unfold z
      fun_prop
    · intro t ht
      have hre := congrArg Complex.re ht
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re, z_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
  refine hlog.mono' (hJ.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro t
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (Complex.abs_re_le_norm _).trans
    ((Finset.single_le_sum (f := fun k => ‖coeff (z σ t) k‖) (fun k _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (partial_sum_vertical_bound σ t hc hc' hσ (n+1)))

lemma actual_integrable (σ c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (hσ : c ≤ σ/2)
    (J : ℝ → ℂ) (hJ : Integrable J)
    (hlog : Integrable (fun t => ‖J t‖ * B σ c t)) :
    Integrable (fun t => J t * ((digamma (z σ t)).re : ℂ)) := by
  have hσ' : 0 < σ := by linarith
  have hlim (t : ℝ) := partial_tendsto σ hσ' t
  have hmeas : AEStronglyMeasurable (total σ) := by
    exact aestronglyMeasurable_of_tendsto_ae _ (fun N =>
      (partial_continuous σ hσ' N).aestronglyMeasurable) (Filter.Eventually.of_forall hlim)
  have hB (t : ℝ) : ‖total σ t‖ ≤ B σ c t := by
    exact le_of_tendsto (hlim t).norm
      (Filter.Eventually.of_forall fun N => partial_norm σ c t hc hc' hσ N)
  have hprod : Integrable (fun t => J t * total σ t) :=
    hlog.mono' (hJ.aestronglyMeasurable.mul hmeas) (Filter.Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _))
  have hsum := hprod.add (hJ.mul_const ((digamma (1:ℂ)).re : ℂ))
  convert hsum using 1
  ext t
  simp only [Pi.add_apply]
  rw [total_eq σ t hσ']
  ring

lemma actual_digamma_pair (a σ c : ℝ) (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1)
    (hσ : c ≤ σ/2) (J H : ℝ → ℂ)
    (hJ : Integrable J) (hH : Integrable H)
    (hconv : (GBLinnikMinorPoisson.poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ] J) = H)
    (hmass : (∫ t, J t) = ∫ t, H t)
    (hJlog : Integrable (fun t => ‖J t‖ * B (a+σ) c t))
    (hHlog : Integrable (fun t => ‖H t‖ * B σ c t)) :
    (∫ t, J t * ((digamma (z (a+σ) t)).re : ℂ)) =
      ∫ t, H t * ((digamma (z σ t)).re : ℂ) := by
  have hσ' : 0 < σ := by linarith
  have hj := coeff_integrable (a+σ) c hc hc' (by linarith) J hJ hJlog
  have hh := coeff_integrable σ c hc hc' hσ H hH hHlog
  have h := digamma_coeff_series_pair a σ c ha hc hc' hσ J H hJ hH hconv hmass
    hj hh hJlog hHlog
  simp_rw [total_eq (a+σ) _ (by positivity), total_eq σ _ hσ', mul_sub] at h
  have hJi := actual_integrable (a+σ) c hc hc' (by linarith) J hJ hJlog
  have hHi := actual_integrable σ c hc hc' hσ H hH hHlog
  rw [integral_sub hJi (hJ.mul_const _), integral_sub hHi (hH.mul_const _),
    integral_mul_const, integral_mul_const, hmass] at h
  exact sub_left_inj.mp h

#print axioms actual_digamma_pair
#print axioms total_eq
end GBLinnikWeilDigammaActual
