import GBLinnikMajorAnalyticMellinShift

open Complex Set MeasureTheory Filter
open scoped Topology
namespace GBLinnikMajorAnalyticPrimeShift
open GBLinnikMajorAnalyticGammaLaplace GBLinnikMajorAnalyticResidue GBLinnikMajorAnalyticMellinShift
open GBLinnikWeilDirichletPrime GBLinnikMajorAnalyticMellinPrime
open GBLinnikMajorAnalyticComplexEuler

noncomputable section

/-- Mellin contour shift of the genuine prime Laplace series. The hypotheses
are the classical analytic data about the regularized Dirichlet L-function,
including the left-line integrability and exhaustion of the actual residues.
The prime-side transform, kernel holomorphy, horizontal convergence, residue
signs, and normalization are all discharged here. -/
theorem exact_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) {a b : ℝ} (ha : 0<a) (ha' : a<1) (hb : 1<b)
    (F : ℂ → ℂ) (δ : ℂ) (hF : AnalyticOnNhd ℂ F H) (hF1 : F 1 ≠ 0)
    (lo hi : ℕ → ℝ) (hlo : Tendsto lo atTop atBot) (hhi : Tendsto hi atTop atTop)
    (hloabs : Tendsto (fun n => |lo n|) atTop atTop)
    (hhiabs : Tendsto (fun n => |hi n|) atTop atTop)
    (hsign : ∀ n, lo n < 0 ∧ 0 < hi n)
    (S : ℕ → Finset ℂ) (R : ℂ)
    (hZeros : ∀ n p, p ∈ Icc a b ×ℂ Icc (lo n) (hi n) → (F p = 0 ↔ p ∈ S n))
    (hIn : ∀ n p, p ∈ S n → a < p.re ∧ p.re < b ∧ lo n < p.im ∧ p.im < hi n)
    (hOrd : ∀ n p, p ∈ S n → analyticOrderAt F p ≠ ⊤)
    (hRes : Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt F p:ℂ)*K z p) atTop (𝓝 R))
    (hR : ∀ t, -logDeriv F (s b t) + δ/(s b t-1) = -logDeriv χ.LFunction (s b t))
    {C : ℝ} (hC : 0≤C) (k : ℕ)
    (hHor : ∀ m, ∀ t ∈ ({lo m,hi m}:Set ℝ), ∀ σ ∈ Icc a b,
      ‖-logDeriv F (s σ t)+δ/(s σ t-1)‖ ≤ C*(1+|t|)^k)
    (hLeft : Integrable (fun t : ℝ =>
      (-logDeriv F (s a t)+δ/(s a t-1))*K z (s a t))) :
    (∑' n : ℕ, c χ n*Complex.exp (-((n+1:ℕ):ℂ)*z)) =
      δ*K z 1 - R + (1/(2*Real.pi):ℝ) •
        (∫ t : ℝ, (-logDeriv F (s a t)+δ/(s a t-1))*K z (s a t)) := by
  let G (s₀ : ℂ) := -logDeriv F s₀ + δ/(s₀-1)
  let P (s₀ : ℂ) := G s₀*K z s₀
  have hab : a≤b := ha'.le.trans hb.le
  have hHlo := horizontal_vanish hz ha hab hloabs G hC k
    (Eventually.of_forall fun m σ hσ => hHor m _ (by simp) _ hσ)
  have hHhi := horizontal_vanish hz ha hab hhiabs G hC k
    (Eventually.of_forall fun m σ hσ => hHor m _ (by simp) _ hσ)
  have hH := hHlo.sub hHhi
  rw [sub_self] at hH
  have hZ := hRes.const_sub (δ*K z 1)
  have hB : Integrable (fun t => P (s b t)) := by
    simp only [P,G,hR]
    exact right_line_integrable χ hz hb
  have hRct : ∀ᶠ m in atTop, rectBoundaryIntegral P a b (lo m) (hi m) =
      2*(Real.pi:ℂ)*I*(δ*K z 1 - ∑ p ∈ S m, (analyticOrderNatAt F p:ℂ)*K z p) := by
    apply Eventually.of_forall
    intro m
    have hSub : Icc a b ×ℂ Icc (lo m) (hi m) ⊆ H :=
      fun p hp => ha.trans_le (Complex.mem_reProdIm.mp hp).1.1
    exact rectBoundaryIntegral_neg_logDeriv_add_pole_mul F (K z) (S m) δ ha' hb
      (hsign m).1 (hsign m).2 (hF.mono hSub) ((K_analytic z hz).mono hSub)
      (hZeros m) (hIn m) (hOrd m) hF1
  have hShift := contour_limit (F:=P) hlo hhi hLeft hB hH hZ hRct
  have hE := right_line_integral χ hz hb
  simp only [P,G,hR] at hShift
  rw [hE] at hShift
  exact hShift.trans (add_comm _ _)

end
end GBLinnikMajorAnalyticPrimeShift
#print axioms GBLinnikMajorAnalyticPrimeShift.exact_shift
