import GBLinnikSelbergMellinAnalytic
import GBLinnikSelbergMellinHorizontal
import GBLinnikMajorAnalyticMellinShift

open Complex Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace GBLinnikSelbergMellinShift
open GBLinnikSelbergMellinPrime GBLinnikSelbergMellinAnalytic GBLinnikSelbergMellinHorizontal
open GBLinnikSelbergMellinTransform GBLinnikWeilDirichletPrime
open GBLinnikMajorAnalyticResidue GBLinnikMajorAnalyticComplexEuler
open GBLinnikMajorAnalyticMellinShift (contour_limit)

lemma kernel_analytic {N δ : ℝ} (hN : 0<N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    AnalyticOnNhd ℂ (kernel N δ) H := by
  intro z hz
  have hE : AnalyticAt ℂ (fun w : ℂ => (N:ℂ)^w) z := by
    have hh : Differentiable ℂ (fun w : ℂ => (N:ℂ)^w) := fun w =>
      (hasStrictDerivAt_const_cpow (x:=(N:ℂ)) (y:=w) (.inl (ofReal_ne_zero.mpr hN.ne'))).hasDerivAt.differentiableAt
    exact hh.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)
  exact hE.mul (mellin_analytic hδ₀ hδ₁ z hz)

theorem exact_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N δ : ℝ} (hN : 1≤N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) {a b : ℝ} (ha : 1/4≤a) (ha' : a<1) (hb : 1<b)
    (F : ℂ → ℂ) (flag : ℂ) (hF : AnalyticOnNhd ℂ F H) (hF1 : F 1 ≠ 0)
    (lo hi : ℕ → ℝ) (hlo : Tendsto lo atTop atBot) (hhi : Tendsto hi atTop atTop)
    (hloabs : Tendsto (fun n => |lo n|) atTop atTop)
    (hhiabs : Tendsto (fun n => |hi n|) atTop atTop)
    (hsign : ∀ n, lo n < 0 ∧ 0 < hi n)
    (S : ℕ → Finset ℂ) (R : ℂ)
    (hZeros : ∀ n p, p ∈ Icc a b ×ℂ Icc (lo n) (hi n) → (F p = 0 ↔ p ∈ S n))
    (hIn : ∀ n p, p ∈ S n → a < p.re ∧ p.re < b ∧ lo n < p.im ∧ p.im < hi n)
    (hOrd : ∀ n p, p ∈ S n → analyticOrderAt F p ≠ ⊤)
    (hRes : Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt F p:ℂ)*kernel N δ p) atTop (𝓝 R))
    (hR : ∀ t, -logDeriv F (s b t) + flag/(s b t-1) = -logDeriv χ.LFunction (s b t))
    {C : ℝ} (hC : 0≤C)
    (hHor : ∀ m, ∀ t ∈ ({lo m,hi m}:Set ℝ), ∀ σ ∈ Icc a b,
      ‖-logDeriv F (s σ t)+flag/(s σ t-1)‖ ≤ C*(1+|t|))
    (hLeft : Integrable (fun t : ℝ =>
      (-logDeriv F (s a t)+flag/(s a t-1))*kernel N δ (s a t))) :
    (∑' n : ℕ, c χ n * weight δ (((n+1:ℕ):ℝ)/N)) =
      flag*kernel N δ 1 - R + (1/(2*Real.pi):ℝ) •
        (∫ t : ℝ, (-logDeriv F (s a t)+flag/(s a t-1))*kernel N δ (s a t)) := by
  have hNp : 0<N := by linarith
  let G (s₀ : ℂ) := -logDeriv F s₀ + flag/(s₀-1)
  let P (s₀ : ℂ) := G s₀*kernel N δ s₀
  have hab : a≤b := ha'.le.trans hb.le
  have hHlo := horizontal_vanish hN hδ₀ hδ₁ ha hab hloabs G hC
    (Eventually.of_forall fun m σ hσ => hHor m _ (by simp) _ hσ)
  have hHhi := horizontal_vanish hN hδ₀ hδ₁ ha hab hhiabs G hC
    (Eventually.of_forall fun m σ hσ => hHor m _ (by simp) _ hσ)
  have hH := hHlo.sub hHhi
  rw [sub_self] at hH
  have hZ := hRes.const_sub (flag*kernel N δ 1)
  have hB : Integrable (fun t => P (s b t)) := by
    simp only [P,G,hR]
    exact right_line_integrable χ hNp hδ₀ hδ₁ hb
  have hRct : ∀ᶠ m in atTop, rectBoundaryIntegral P a b (lo m) (hi m) =
      2*(Real.pi:ℂ)*I*(flag*kernel N δ 1 - ∑ p ∈ S m, (analyticOrderNatAt F p:ℂ)*kernel N δ p) := by
    apply Eventually.of_forall
    intro m
    have hSub : Icc a b ×ℂ Icc (lo m) (hi m) ⊆ H :=
      fun p hp => (show 0<a by linarith).trans_le (Complex.mem_reProdIm.mp hp).1.1
    exact rectBoundaryIntegral_neg_logDeriv_add_pole_mul F (kernel N δ) (S m) flag ha' hb
      (hsign m).1 (hsign m).2 (hF.mono hSub) ((kernel_analytic hNp hδ₀ hδ₁).mono hSub)
      (hZeros m) (hIn m) (hOrd m) hF1
  have hShift := contour_limit (F:=P) hlo hhi hLeft hB hH hZ hRct
  have hE := right_line χ hNp hδ₀ hδ₁ hb
  simp only [P,G,hR] at hShift
  rw [hE] at hShift
  exact hShift.trans (add_comm _ _)


end GBLinnikSelbergMellinShift
#print axioms GBLinnikSelbergMellinShift.exact_shift
