import GBLinnikMajorAnalyticCompactIdentification

open MeasureTheory Set Complex Filter
namespace GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactGamma GBLinnikMajorAnalyticCompactTransfer
open GBLinnikMajorAnalyticCompactIdentification GBLinnikMajorAnalyticCompactSlice
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikE2SignedGamma (Z Z_re)
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticContourPrincipalData (chi)
open GBLinnikMajorAnalyticPrimitiveLaplaceBudget
open GBLinnikMajorAnalyticQuarterCert (pref)
open GBLinnikWeilDirichletPrime (c)
open XiZeros
open Classical

noncomputable section
abbrev J := GBLinnikLaplaceTail.kernel (6/5)
def paramN (N : ℕ) : ℝ := (6/5)/N

def hw {q : ℕ} (χ : DirichletCharacter ℂ q) (lam β v : ℝ) : ℂ :=
  let w := Z lam (frequency lam β v)
  (∑' n : ℕ, c χ n*Complex.exp (-((n+1:ℕ):ℂ)*w)) -
    if χ=1 then w⁻¹ else 0

def centered {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ) : ℂ :=
  compact N q χ β - if χ=1 then (N:ℂ)*main ((N:ℝ)*β) else 0

theorem conv_identity {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hN : 0<N) (β : ℝ) (G : ℝ→ℂ) (hG : Integrable (fun v => J v*G v)) :
    let R := fun v => hw χ (paramN N) β v + G v
    Integrable (fun v => J v*R v) ∧
    centered χ N β = -(∫ v, J v*G v) + ∫ v, J v*R v := by
  intro R
  have hh : Integrable (fun v => J v*hw χ (paramN N) β v) ∧
      (∫ v, J v*hw χ (paramN N) β v) = centered χ N β :=
    centered_transfer N q hN χ β
  have hR : (fun v => J v*R v) =
      fun v => J v*hw χ (paramN N) β v+J v*G v := by
    funext v
    unfold R
    ring
  rw [hR]
  refine ⟨hh.1.add hG,?_⟩
  rw [integral_add hh.1 hG, hh.2]
  ring

theorem primitive_compact_assembly {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ≠1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (hN : 0<N) {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U)
    (hMass : (∫ v : ℝ, ‖J v‖)≤2.081) :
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
        (23/4+(9/2)*(Real.log ((q:ℝ)*(|u|+5))+1)) := by
  intro lam G R
  have hlam : 0<lam := by unfold lam paramN; positivity
  have hh := nonprincipal_compact_gamma χ hχ hp hGRH hlam hL hU hV hMass
  refine ⟨⟨?_,hh.2⟩,?_⟩
  · filter_upwards [hh.1] with β hβ
    exact conv_identity χ hN β (G β) hβ
  · intro β v u
    unfold R hw G packet
    simpa only [hχ,ite_false,sub_zero] using nonprincipal_residual χ hχ hp hGRH (u:=u) hlam

theorem principal_compact_assembly (hGRH : rightNonvanishing)
    {N : ℕ} (hN : 0<N) {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U)
    (hMass : (∫ v : ℝ, ‖J v‖)≤2.081) :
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
        (13+(9/2)*(Real.log (|u|+5)+1+32/15)) := by
  intro lam G R
  have hlam : 0<lam := by unfold lam paramN; positivity
  have hh := principal_compact_gamma hGRH hlam hL hU hV hMass
  refine ⟨⟨?_,hh.2⟩,?_⟩
  · filter_upwards [hh.1] with β hβ
    exact conv_identity chi hN β (G β) hβ
  · intro β v u
    have hz : 0<(Z lam u).re := by rwa [Z_re]
    unfold R hw G packet
    simpa only [pole_eq hz, show chi=1 from rfl,ite_true] using principal_residual hGRH (u:=u) hlam

end
end GBLinnikMajorAnalyticCompactAssembly
#print axioms GBLinnikMajorAnalyticCompactAssembly.primitive_compact_assembly
#print axioms GBLinnikMajorAnalyticCompactAssembly.principal_compact_assembly
