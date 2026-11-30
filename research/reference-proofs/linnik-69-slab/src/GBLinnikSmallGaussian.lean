import GBLinnikSmallRowBound
import GBLinnikMinorConjugate

open Complex Finset Real
noncomputable section
namespace GBLinnikSmallGaussian
open GBLinnikE2SignedGamma (Z)
open GBLinnikMinorConjugate GBLinnikSmallScalar GBLinnikSmallRowBound
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs

theorem nonprincipal_gaussian_small {q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    (hGRH : rightNonvanishing) {lam w u U Y L : ℝ} (hl : 0<lam) (hw : |w|≤U)
    (hu : 0<u) (hu' : u≤1/250) (hU : U=2*π/(u*cD^2))
    (hY : 1<Y) (hL : 50≤L) (hYL : L≤Real.log Y) (hQ : (q:ℝ)≤u*cD*√Y) :
    letI := Fintype.ofFinite (PrimitiveNonprincipal q)
    Scale u Y*(∑ χ : PrimitiveNonprincipal q, ‖gaussSum χ.val ψ‖ *
      (√(2*lam/Real.pi)*‖∑' z : zeros χ.val, (analyticOrderNatAt χ.val.LFunction z.val : ℂ) *
          GBLinnikMajorAnalyticGammaLaplace.K (Z lam w) z.val‖))
      ≤ (3/4:ℝ)*(∑ χ : PrimitiveNonprincipal q, ‖gaussSum χ.val ψ‖) := by
  letI := Fintype.ofFinite (PrimitiveNonprincipal q)
  have h (χ : PrimitiveNonprincipal q) := actual_nonprincipal_bound χ.val χ.property.1
    χ.property.2 hGRH hu hu' hU hY hL hYL hQ
  have hS := gauss_average_small ψ hGRH hl hw (fun χ => (h χ).1)
  have hC : 0≤Scale u Y := by unfold Scale cD; positivity [Real.log_pos hY]
  refine (mul_le_mul_of_nonneg_left hS hC).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro χ hχ
  have hnn := norm_nonneg (gaussSum χ.val ψ)
  have hB := mul_le_mul_of_nonneg_left (h χ).2.le hnn
  convert hB using 1 <;> ring

#print axioms nonprincipal_gaussian_small
end GBLinnikSmallGaussian
