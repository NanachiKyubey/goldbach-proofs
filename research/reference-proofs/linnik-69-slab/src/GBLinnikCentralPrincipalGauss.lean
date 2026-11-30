import GBLinnikCentralPrincipalBudget
import GBLinnikMajorAnalyticCompactRamanujan

open Real
namespace GBLinnikCentralPrincipalGamma
open XiZeros GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikE2SignedGamma (Z)
open GBLinnikSmallPhysicalParameters GBLinnikMajorAnalyticCompactGauss

/-- Direct script-arc principal coefficient, with its actual reduced phase. -/
theorem principal_gauss_budget (hGRH : rightNonvanishing) {N q a : ℕ} [NeZero q]
    (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : (23/2500:ℝ)*√(Yof N) ≤ q) (ha : a.Coprime q)
    {w : ℝ} (hw : |w| ≤ Umax q (Yof N)) :
    ‖(gauss (phase q a) (1 : DirichletCharacter ℂ q) / (q.totient:ℂ)) *
      (∑' z : NontrivialZero, (analyticOrderNatAt riemannZeta z.val:ℂ) *
        K (Z (Yof N)⁻¹ w) z.val)‖ ≤
      (1/100000000:ℝ) * ((Yof N)^(3/4:ℝ)*Real.log (Yof N)) := by
  rw [norm_mul,norm_div,GBLinnikMajorAnalyticCompactRamanujan.principal_gauss q a ha,
    Complex.norm_intCast,Complex.norm_natCast]
  exact principal_budget_physical hGRH hN hq hw

#print axioms principal_gauss_budget
end GBLinnikCentralPrincipalGamma
