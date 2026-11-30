import GBLinnikWeilShortTailCertificate
import GBLinnikWeilSaturation

open Set
namespace GBLinnikWeilShortBand
open GBLinnikWeilCentralGrid GBLinnikWeilTailMassNumerical
open GBLinnikWeilShortTailCertificate GBLinnikWeilSaturation

theorem global {U c α : ℝ} (hU : 0 ≤ U) (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hαt : 1 ≤ α*(978/1000))
    (h : ∀ t ∈ Icc (0:ℝ) (9/5), G U t ≤ c*W t+α*conv U t) :
    ∀ t : ℝ, G U t ≤ c*W t+α*conv U t := by
  have hp (t : ℝ) (ht : 0 ≤ t) : G U t ≤ c*W t+α*conv U t := by
    by_cases he : t ≤ 9/5
    · exact h t ⟨ht,he⟩
    have htail := mul_le_mul_of_nonneg_left (shortened_tail hU (le_of_not_ge he)) hα
    have hg : G U t ≤ α*((978/1000)*G U t) := by
      rw [← mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hαt (G_nonneg hU t)
    have hw : 0 ≤ c*W t := mul_nonneg hc (nonneg_hat t)
    linarith only [htail,hg,hw]
  intro t
  by_cases ht : 0 ≤ t
  · exact hp t ht
  · simpa only [G_even,W_even,conv_even] using hp (-t) (neg_nonneg.mpr (le_of_not_ge ht))

theorem saturated_global {U c α : ℝ} (hU : (18/5:ℝ) ≤ U) (hc : 0 ≤ c)
    (hα : 0 ≤ α) (hαt : 1 ≤ α*(978/1000))
    (h : ∀ t ∈ Icc (0:ℝ) (9/5), G (18/5) t ≤ c*W t+α*conv (18/5) t) :
    ∀ t : ℝ, G U t ≤ c*W t+α*conv U t := by
  have h0 : (0:ℝ) ≤ 18/5 := by norm_num
  exact global (h0.trans hU) hc hα hαt
    (bounded_uses_single_saturated_U h0 hU (by norm_num) hα h)

theorem interval_global {U Ulo Uhi c α : ℝ} (hlo : 0 ≤ Ulo) (ha : Ulo ≤ U) (hb : U ≤ Uhi)
    (hc : 0 ≤ c) (hα : 0 ≤ α) (hαt : 1 ≤ α*(978/1000))
    (h : ∀ t ∈ Icc (0:ℝ) (9/5), G Uhi t ≤ c*W t+α*conv Ulo t) :
    ∀ t : ℝ, G U t ≤ c*W t+α*conv U t := by
  have hU : 0 ≤ U := hlo.trans ha
  apply global hU hc hα hαt
  intro t ht
  have hG : G U t ≤ G Uhi t := GBLinnikWeilIntegralParameters.joint_mono_U hU hb _
  exact hG.trans ((h t ht).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (conv_mono_U hlo ha t) hα)))

#print axioms saturated_global
#print axioms interval_global
end GBLinnikWeilShortBand
