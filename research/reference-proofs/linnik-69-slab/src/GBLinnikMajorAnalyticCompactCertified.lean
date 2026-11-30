import GBLinnikMajorAnalyticCompactAssembly
import GBLinnikCompactFullL1

open MeasureTheory Set Complex Filter
namespace GBLinnikMajorAnalyticCompactCertified
open GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactGamma GBLinnikMajorAnalyticCompactSlice
open GBLinnikMajorAnalyticContourPrincipalData (chi)
open GBLinnikMajorAnalyticQuarterCert (pref)
open XiZeros
noncomputable section

theorem primitive {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ≠1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (hN : 0<N) {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U)
    :
    let lam := paramN N
    let G := packet (ι:=zeros χ) Subtype.val (fun r => analyticOrderNatAt χ.LFunction r.val) lam
    let R := fun β v => hw χ lam β v + G β v
    ((∀ᵐ β ∂(volume : Measure ℝ).restrict (Ioc (-L) L),
      Integrable (fun v => J v*R β v) ∧
      centered χ N β = -(∫ v, J v*G β v) + ∫ v, J v*R β v) ∧
    IntervalIntegrable (fun β => ‖∫ v, J v*G β v‖^2) volume (-L) L ∧
    (∫ β in -L..L, ‖∫ v, J v*G β v‖^2) ≤ energyScale q U*2.088^2) ∧
    ∀ β v,
      let u := frequency lam β v
      ‖R β v‖ ≤ pref*lam^(-(1/4:ℝ))*(1+√|u|)*
        (23/4+(9/2)*(Real.log ((q:ℝ)*(|u|+5))+1)) :=
  primitive_compact_assembly χ hχ hp hGRH hN hL hU hV GBLinnikCompactL1.kernel_l1_numeric

theorem principal (hGRH : rightNonvanishing)
    {N : ℕ} (hN : 0<N) {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U)
    :
    let lam := paramN N
    let G := packet (ι:=NontrivialZero) Subtype.val (fun r => analyticOrderNatAt riemannZeta r.val) lam
    let R := fun β v => hw chi lam β v + G β v
    ((∀ᵐ β ∂(volume : Measure ℝ).restrict (Ioc (-L) L),
      Integrable (fun v => J v*R β v) ∧
      centered chi N β = -(∫ v, J v*G β v) + ∫ v, J v*R β v) ∧
    IntervalIntegrable (fun β => ‖∫ v, J v*G β v‖^2) volume (-L) L ∧
    (∫ β in -L..L, ‖∫ v, J v*G β v‖^2) ≤ energyScale 1 U*2.088^2) ∧
    ∀ β v,
      let u := frequency lam β v
      ‖R β v‖ ≤ pref*lam^(-(1/4:ℝ))*(1+√|u|)*
        (13+(9/2)*(Real.log (|u|+5)+1+32/15)) :=
  principal_compact_assembly hGRH hN hL hU hV GBLinnikCompactL1.kernel_l1_numeric

end
end GBLinnikMajorAnalyticCompactCertified
#print axioms GBLinnikMajorAnalyticCompactCertified.primitive
#print axioms GBLinnikMajorAnalyticCompactCertified.principal
