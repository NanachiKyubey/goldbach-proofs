import GBLinnikWeilUniversalTail
import GBLinnikWeilIntegralParameters

open Set MeasureTheory
namespace GBLinnikWeilSaturation
open GBLinnikWeilCentralGrid GBLinnikWeilJointShape GBLinnikWeilEndpoint
open GBLinnikWeilOptimizer GBLinnikWeilIntegralParameters GBLinnikWeilTailMassNumerical

theorem saturated {T U₀ U : ℝ} (hT : 0 ≤ T) (h0 : 2*T ≤ U₀) (hU : U₀ ≤ U) :
    maxJoint U T = maxJoint U₀ T := by
  have h00 : 0 ≤ U₀ := by linarith
  by_cases h : T=0
  · subst T
    rw [small_T_zero_max (by norm_num) (by norm_num) (h00.trans hU),
      small_T_zero_max (by norm_num) (by norm_num) h00]
  have hp : 0 < T := lt_of_le_of_ne hT (Ne.symm h)
  have hT₂ : 2*T ≤ U := h0.trans hU
  have hab := bracket_initial_upper (U:=U) hp
  rw [min_eq_left hT₂] at hab
  obtain ⟨v,hv,he⟩ := maximizing_bracket (U:=U) (a:=0) (b:=2*T) hp le_rfl
    (by positivity) hT₂ (by simp [F]) hab
  apply le_antisymm
  · rw [he]
    exact joint_le_maxJoint hv.1 (hv.2.trans h0)
  · exact joint_mono_U h00 hU T

theorem conv_mono_U {U₀ U : ℝ} (h₀ : 0 ≤ U₀) (hU : U₀ ≤ U) (t : ℝ) :
    conv U₀ t ≤ conv U t := by
  unfold conv
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono (integ_product h₀ (measurable_const.sub measurable_id))
    (integ_product (h₀.trans hU) (measurable_const.sub measurable_id))
  intro s
  exact mul_le_mul_of_nonneg_left (joint_mono_U h₀ hU _) (nonneg_hat _)

theorem bounded_uses_single_saturated_U {Tmax U₀ U c α : ℝ}
    (h0 : 0 ≤ U₀) (hU : U₀ ≤ U) (hTmax : 2*Tmax ≤ U₀) (hα : 0 ≤ α)
    (h : ∀ t ∈ Icc (0:ℝ) Tmax, G U₀ t ≤ c*W t+α*conv U₀ t) :
    ∀ t ∈ Icc (0:ℝ) Tmax, G U t ≤ c*W t+α*conv U t := by
  intro t ht
  have he : G U t = G U₀ t := by
    unfold G
    rw [abs_of_nonneg ht.1]
    exact saturated ht.1 (by linarith [ht.2]) hU
  rw [he]
  exact (h t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (conv_mono_U h0 hU t) hα))

#print axioms bounded_uses_single_saturated_U
end GBLinnikWeilSaturation
