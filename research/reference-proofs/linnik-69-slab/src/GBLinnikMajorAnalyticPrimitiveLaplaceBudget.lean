import GBLinnikMajorAnalyticQuarterCert
import GBLinnikMajorAnalyticContourNonprincipal

open Complex MeasureTheory
namespace GBLinnikMajorAnalyticPrimitiveLaplaceBudget
open GBLinnikMajorAnalyticQuarterCert
open GBLinnikMajorAnalyticQuarterActualIntegral
open GBLinnikMajorAnalyticContourNonprincipal GBLinnikMajorAnalyticContourPrincipal
open GBLinnikMajorAnalyticContourPrincipalData
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticCompletedZeros
open GBLinnikWeilDirichletPrime (c)
open GBLinnikE2SignedGamma XiZeros
noncomputable section

/-- Complete pointwise residual after subtracting the actual primitive
nonprincipal Γ zero sum, in the same angle and scale as the major arc. -/
theorem nonprincipal_residual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ≠1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {lam u : ℝ} (hlam : 0<lam) :
    ‖(∑' n : ℕ, c χ n*Complex.exp (-((n+1:ℕ):ℂ)*Z lam u))+
      (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*K (Z lam u) r.val)‖ ≤
      pref*lam^(-(1/4:ℝ))*(1+√|u|)*
        (23/4+(9/2)*(Real.log ((q:ℝ)*(|u|+5))+1)) := by
  have hz : 0<(Z lam u).re := by rwa [Z_re]
  have hd := nonprincipal_error χ hχ hp hGRH hz
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have he := concrete_envelope (u:=u) (q:=(q:ℝ)) (c:=0) (A:=23/4) hlam hq (by norm_num) (by norm_num)
  rw [actual_nonprincipal_shift χ hχ hp hGRH hz]
  rw [show ∀ (S I : ℂ), -S+I+S=I by intro S I; ring]
  exact hd.trans (by simpa only [add_zero] using he)

/-- The corresponding residual after subtracting the genuine principal pole
and the genuine ζ zero contribution. -/
theorem principal_residual (hGRH : rightNonvanishing) {lam u : ℝ} (hlam : 0<lam) :
    ‖(∑' n : ℕ, c chi n*Complex.exp (-((n+1:ℕ):ℂ)*Z lam u))
      -K (Z lam u) 1+
      (∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*K (Z lam u) r.val)‖ ≤
      pref*lam^(-(1/4:ℝ))*(1+√|u|)*
        (13+(9/2)*(Real.log (|u|+5)+1+32/15)) := by
  have hz : 0<(Z lam u).re := by rwa [Z_re]
  have hd := principal_error hGRH hz
  have he := concrete_envelope (u:=u) (q:=1) (c:=32/15) (A:=13) hlam (by norm_num) (by norm_num) (by norm_num)
  rw [actual_principal_shift hGRH hz]
  rw [show ∀ (P S I : ℂ), P-S+I-P+S=I by intro P S I; ring]
  exact hd.trans (by simpa only [one_mul] using he)

end
end GBLinnikMajorAnalyticPrimitiveLaplaceBudget
#print axioms GBLinnikMajorAnalyticPrimitiveLaplaceBudget.nonprincipal_residual
#print axioms GBLinnikMajorAnalyticPrimitiveLaplaceBudget.principal_residual
