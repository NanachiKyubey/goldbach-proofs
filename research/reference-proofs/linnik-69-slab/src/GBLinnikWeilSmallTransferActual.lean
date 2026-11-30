import GBLinnikWeilSmallRows

open MeasureTheory Set
namespace GBLinnikWeilSmallShift
open Real GBLinnikSmallScalar GBLinnikWeilActualArchimedean
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive XiZeros
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
noncomputable section

/-- Small modulus transfer, without any zero counting theorem. The only
remaining inputs are the analytic envelope and its scalar integral. -/
theorem actual_nonprincipal_transfer {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (u U Y L : ℝ) (hu : 0 < u) (hu' : u ≤ 1/250)
    (hU : U = 2*π/(u*cD^2)) (hY : 1 < Y) (hL : 50 ≤ L)
    (hYY : L ≤ Real.log Y) (hQY : (q:ℝ) ≤ u*cD*Real.sqrt Y)
    (H : ℝ → ℝ) (hHc : Continuous H) (hH : AntitoneOn H (Set.Ici 0))
    (hH₀ : ∀ t ≥ 0, 0 ≤ H t)
    (hiR : Integrable (fun t => pad H (3*π/(9/2)) t*Rnon Y U L t)) :
      Summable (fun r : zeros χ => (analyticOrderNatAt χ.LFunction r.val:ℝ)*H |r.val.im|) ∧
      (8/9:ℝ)*(∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℝ)*H |r.val.im|) ≤
        ∫ t, pad H (3*π/(9/2)) t*Rnon Y U L t := by
  exact infinite_transfer (fun r : zeros χ => r.val.im)
    (fun r => (analyticOrderNatAt χ.LFunction r.val:ℝ)) (η (9/2) 0) H (Rnon Y U L)
    (3*π/(9/2)) (8/9) (by norm_num) (eta_continuous (9/2) 0 (by norm_num))
    (eta_integrable (9/2) 0 (by norm_num)) (fun t => eta_nonneg (9/2) 0 t (by norm_num))
    hHc hH hH₀ (fun _ => by positivity) (eta_core_mass (9/2) (by norm_num))
    (fun Z t => nonprincipal_finite_simple χ hχ hp hGRH u U Y L t hu hu' hU hY hL hYY hQY Z)
    hiR

theorem actual_principal_transfer (hGRH : rightNonvanishing) (U : ℝ) (hU : 0 < U)
    (H : ℝ → ℝ) (hHc : Continuous H) (hH : AntitoneOn H (Set.Ici 0))
    (hH₀ : ∀ t ≥ 0, 0 ≤ H t)
    (hiR : Integrable (fun t => pad H 8 t*Rprin U t)) :
      Summable (fun r : NontrivialZero => (analyticOrderNatAt riemannZeta r.val:ℝ)*H |r.val.im|) ∧
      (5/6:ℝ)*(∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℝ)*H |r.val.im|) ≤
        ∫ t, pad H 8 t*Rprin U t := by
  exact infinite_transfer (fun r : NontrivialZero => r.val.im)
    (fun r => (analyticOrderNatAt riemannZeta r.val:ℝ)) principalρ H (Rprin U)
    8 (5/6) (by norm_num) principalρ_continuous principalρ_integrable principalρ_nonneg
    hHc hH hH₀ (fun _ => by positivity) principal_core_mass
    (fun Z t => principal_finite_simple hGRH t U hU Z) hiR

#print axioms actual_nonprincipal_transfer
#print axioms actual_principal_transfer
end
end GBLinnikWeilSmallShift
