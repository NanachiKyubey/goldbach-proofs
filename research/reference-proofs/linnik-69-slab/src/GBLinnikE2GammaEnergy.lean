import GBLinnikE2SignedGamma

open MeasureTheory Real Set
noncomputable section
namespace GBLinnikE2GammaEnergy
open GBLinnikE2FullZeroBudget GBLinnikE2Tail GBLinnikE2ActualCover GBLinnikE2SignedGamma
open GBLinnikMajorAnalyticPoissonHead GBLinnikMajorAnalyticPoissonHeadEnergy
open GBLinnikMajorAnalyticPoissonActual GBLinnikMajorAnalyticPoissonUniform
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticCompletedZeros

theorem signed_packet_energy {ι : Type*} {q : ℕ} [NeZero q] {U k : ℝ}
    (hU : 60≤U) (hk : 0≤k) (hk' : k≤32/15)
    (lam : ℝ) (hl : 0<lam) (γ : ι → ℝ) (c : ι → ℂ)
    (hCont : ∀ ε : ℝ, |ε|≤1 → ContinuousOn (Packet lam γ c ε) (Icc 0 (B U)))
    (hHead : ∀ ε : ℝ, |ε|≤1 → ∀ v : ℝ, 0≤v → v≤1 →
         ‖Packet lam γ c ε v‖ ≤ headB q k)
    (hTail : ∀ ε : ℝ, |ε|≤1 → (21/10)*tail U (Packet lam γ c ε) ≤ 15*U*(D q U 0)^2) :
    (∫ u in -U..U, energy lam γ c u)/(2*Real.pi) ≤ 17*U*(D q U 0)^2 := by
  apply symmetric_budget (q:=q) hU hk hk' (energy lam γ c)
    (Packet lam γ c 1) (Packet lam γ c (-1))
    (energy_continuous_halves lam hl γ c (by linarith) hCont)
  · intro u hu
    obtain ⟨hv,hv'⟩ := head_param hu
    have hexp : Real.exp (-B u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)
    rcases le_total 0 u with hu0 | hu0
    · rw [energy_eq lam hl γ c 1 u (arg_Z_pos hl hu0)]
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hHead 1 (by norm_num) (B u) hv hv') 2
      exact (mul_le_of_le_one_left (sq_nonneg _) hexp).trans hs
    · rw [energy_eq lam hl γ c (-1) u (arg_Z_neg hl hu0)]
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hHead (-1) (by norm_num) (B u) hv hv') 2
      exact (mul_le_of_le_one_left (sq_nonneg _) hexp).trans hs
  · intro u hu _
    exact energy_eq lam hl γ c 1 u (arg_Z_pos hl (headRadius_nonneg.trans hu))
  · intro u hu _
    rw [energy_eq lam hl γ c (-1) (-u) (arg_Z_neg hl (neg_nonpos.mpr (headRadius_nonneg.trans hu))),
      B_even]
  · exact hTail 1 (by norm_num)
  · exact hTail (-1) (by norm_num)

theorem nonprincipal_gamma_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (lam : ℝ) (hl : 0<lam) (c : Repeated χ → ℂ) (hc : ∀ i, ‖c i‖≤1) {U : ℝ} (hU : 60≤U) :
    let γ := @GBLinnikMajorAnalyticActualWindow.ordinate q _ χ
    (∫ u in -U..U, energy lam γ c u)/(2*Real.pi) ≤ 17*U*(D q U 0)^2 := by
  intro γ
  have hC := coef_bound lam γ c hc
  exact signed_packet_energy (q:=q) (k:=0) hU (by norm_num) (by norm_num) lam hl γ c
    (fun ε he => nonprincipal_continuousOn χ hχ hp hGRH ε he (coef lam γ c) hC (B U))
    (fun ε he _ hv hv' => nonprincipal_head_bound χ hχ hp hGRH ε he (coef lam γ c) hC hv hv')
    (fun ε he => nonprincipal_tail χ hχ hp hGRH ε he (coef lam γ c) hC hU)

theorem principal_gamma_energy (hGRH : rightNonvanishing)
    (lam : ℝ) (hl : 0<lam) (c : RepeatedXi → ℂ) (hc : ∀ i, ‖c i‖≤1) {U : ℝ} (hU : 60≤U) :
    let γ := GBLinnikMajorAnalyticPrincipalWindow.ordinate
    (∫ u in -U..U, energy lam γ c u)/(2*Real.pi) ≤ 17*U*(D 1 U 0)^2 := by
  intro γ
  have hC := coef_bound lam γ c hc
  exact signed_packet_energy (q:=1) (k:=32/15) hU (by norm_num) le_rfl lam hl γ c
    (fun ε he => principal_continuousOn hGRH ε he (coef lam γ c) hC (B U))
    (fun ε he _ hv hv' => principal_head_bound hGRH ε he (coef lam γ c) hC hv hv')
    (fun ε he => principal_tail hGRH ε he (coef lam γ c) hC hU)

#print axioms nonprincipal_gamma_energy
#print axioms principal_gamma_energy
end GBLinnikE2GammaEnergy
