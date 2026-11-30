import GBLinnikWeilExponentialTail
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Set MeasureTheory
namespace GBLinnikWeilUpperTail

theorem linear_exp_integrable {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun s : ℝ => s*Real.exp (-δ*s)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1)
    (by norm_num) (by norm_num) hδ
  simpa only [Real.rpow_one,neg_mul] using h

theorem affine_exponential_integral {δ : ℝ} (hδ : 0 < δ) (A B : ℝ) :
    (∫ s in Ioi (0:ℝ), Real.exp (-δ*s)*(A+B*s)) = A/δ+B/δ^2 := by
  have h0 : IntegrableOn (fun s : ℝ => Real.exp (-δ*s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) _
  have h2 : (∫ s in Ioi (0:ℝ), s*Real.exp (-δ*s)) = 1/δ^2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hδ
    norm_num [Real.rpow_one, Real.rpow_two, neg_mul] at h
    simpa only [div_pow,one_pow,one_div,neg_mul] using h
  simp_rw [show ∀ s : ℝ, Real.exp (-δ*s)*(A+B*s) =
      A*Real.exp (-δ*s)+B*(s*Real.exp (-δ*s)) from fun _ => by ring]
  rw [integral_add (h0.const_mul A) ((linear_exp_integrable hδ).const_mul B),
    integral_const_mul,integral_const_mul,h2,integral_exp_mul_Ioi (neg_neg_of_pos hδ)]
  simp
  ring

/-- Exact affine exponential majorant for the upper convolution tail. -/
theorem tail_bound {δ T logY g0 r0 : ℝ} (hδ : 0 < δ) (_hT : 0 < T) (_hY : 0 < logY)
    (hg0 : 0 ≤ g0) (_hr0 : 0 ≤ r0)
    (g r : ℝ → ℝ) (hgN : ∀ s > 0, 0 ≤ g s) (hrN : ∀ s > 0, 0 ≤ r s)
    (hg : ∀ s > 0, g s ≤ g0*Real.exp (-δ*s))
    (hr : ∀ s > 0, r s ≤ r0+s/(T*logY)) :
    (∫ s in Ioi (0:ℝ), g s*r s) ≤ g0*(r0/δ+1/(T*logY*δ^2)) := by
  have h0 : IntegrableOn (fun s : ℝ => Real.exp (-δ*s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) _
  let B := 1/(T*logY)
  have hI : IntegrableOn (fun s : ℝ => g0*(Real.exp (-δ*s)*(r0+B*s))) (Ioi 0) := by
    have hh : ∀ s : ℝ, g0*(Real.exp (-δ*s)*(r0+B*s)) =
        (g0*r0)*Real.exp (-δ*s)+(g0*B)*(s*Real.exp (-δ*s)) := fun _ => by ring
    simp_rw [hh]
    exact (h0.const_mul _).add ((linear_exp_integrable hδ).const_mul _)
  calc
    _ ≤ ∫ s in Ioi (0:ℝ), g0*(Real.exp (-δ*s)*(r0+B*s)) := by
      refine integral_mono_of_nonneg ?_ hI ?_
      · change ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ g s*r s
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun s hs => mul_nonneg (hgN s hs) (hrN s hs)
      · change ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), g s*r s ≤ g0*(Real.exp (-δ*s)*(r0+B*s))
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun s hs => ?_
        have h := mul_le_mul (hg s hs) (hr s hs) (hrN s hs) (by positivity)
        have he : s/(T*logY) = B*s := by dsimp [B]; ring
        rw [he] at h
        exact h.trans_eq (by ring)
    _ = _ := by
      rw [integral_const_mul,affine_exponential_integral hδ]
      dsimp [B]
      ring

#print axioms tail_bound
end GBLinnikWeilUpperTail
