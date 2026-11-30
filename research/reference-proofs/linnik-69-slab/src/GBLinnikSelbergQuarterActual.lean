import GBLinnikSelbergQuarterIntegral
import GBLinnikSelbergMellinMeasurable
import GBLinnikMajorAnalyticContourPrincipalNorm

open Complex Set MeasureTheory
noncomputable section
namespace GBLinnikSelbergQuarterActual
set_option maxHeartbeats 900000
open GBLinnikSelbergMellinIBP GBLinnikSelbergMellinMeasurable
open GBLinnikSelbergQuarterKernel GBLinnikSelbergQuarterIntegral
open GBLinnikMajorAnalyticContourLeftNorm GBLinnikMajorAnalyticContourPrincipalNorm
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticRowsRepeated
open GBLinnikMajorAnalyticContourPrincipal GBLinnikMajorAnalyticContourXiArch
open XiZeros GBLinnikMajorAnalyticXiCore

lemma meas {δ N : ℝ} (hδ : δ≤1) (hN : 0<N) (G : ℝ→ℂ) (hG : Continuous G) :
      AEStronglyMeasurable (fun t => G t * (N:ℂ)^(p t) * mellin δ (p t)) volume := by
  have hP : Continuous p := by unfold p; fun_prop
  have : NeZero (N:ℂ) := ⟨ofReal_ne_zero.mpr hN.ne'⟩
  have hC : Continuous (fun t => (N:ℂ)^(p t)) := by
    exact (continuous_const_cpow (N:ℂ)).comp hP
  exact ((hG.mul hC).stronglyMeasurable.mul (mellin_stronglyMeasurable hδ p hP)).aestronglyMeasurable

theorem nonprincipal_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {N δ : ℝ} (hN : 0<N) (hLN : 32≤Real.log N) (hqN : (q:ℝ)≤N)
    (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    (1/(2*Real.pi))*‖∫ t : ℝ, -logDeriv χ.LFunction (p t) * (N:ℂ)^(p t) * mellin δ (p t)‖ ≤
      100*N^(1/4:ℝ)*Real.log N := by
  have hh (t : ℝ) : χ.LFunction (p t) ≠ 0 := by
    intro h
    have hX := (completion_zero_iff χ hGRH hχ hp (p t)).mpr
      ⟨by norm_num [p,mul_re],by norm_num [p,mul_re],h⟩
    have hE := GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH ⟨p t,hX⟩
    change (p t).re=1/2 at hE
    simp [p,mul_re] at hE
  have hAna : AnalyticOnNhd ℂ χ.LFunction univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hP : Continuous (fun t : ℝ => p t) := by unfold p; fun_prop
  have hC := GBLinnikMajorAnalyticLogDerivCont.negLogDeriv_continuous hP (fun _ => hAna _ (mem_univ _)) hh
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  apply contour_quarter_le hN hLN hq hqN hδ₀ hδ₁ (fun t => -logDeriv χ.LFunction (p t)) ?_ (meas hδ₁ hN _ hC)
  intro t
  rw [norm_neg]
  have h := nonprincipal_left_norm χ hχ hp hGRH t
  change ‖logDeriv χ.LFunction (p t)‖ ≤ _ at h
  unfold rowBudget at h
  linarith only [h]

theorem principal_error (hGRH : rightNonvanishing) {N δ : ℝ}
    (hN : 1≤N) (hLN : 32≤Real.log N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    (1/(2*Real.pi))*‖∫ t : ℝ, G₁ (p t) * (N:ℂ)^(p t) * mellin δ (p t)‖ ≤
      100*N^(1/4:ℝ)*Real.log N := by
  have hh (t : ℝ) : F₁ (p t) ≠ 0 := by
    intro h
    have hx := (F₁_zero_iff (show 0<(p t).re by simp [p,mul_re])).mp h
    obtain ⟨r,hr⟩ := (xi_zeros_are_nontrivial_zeros _).mp hx
    have he := xi_zero_re hGRH r
    rw [← hr] at he
    simp [p,mul_re] at he
  have hP : Continuous (fun t : ℝ => p t) := by unfold p; fun_prop
  have hpole (t : ℝ) : p t-1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [p,mul_re,sub_re] at he
  have hCont : Continuous (fun t : ℝ => G₁ (p t)) := by
    unfold G₁
    apply Continuous.add
    · exact GBLinnikMajorAnalyticLogDerivCont.negLogDeriv_continuous hP
        (fun _ => F₁_entire _ (mem_univ _)) hh
    · exact continuous_const.div (hP.sub continuous_const) hpole
  have hN' : 0<N := by linarith
  apply contour_quarter_le hN' hLN (q:=1) le_rfl hN hδ₀ hδ₁
    (fun t => G₁ (p t)) ?_ (meas hδ₁ hN' _ hCont)
  intro t
  have h := principal_left_norm hGRH t
  change ‖G₁ (p t)‖ ≤ _ at h
  unfold rowBudget at h
  norm_num at h ⊢
  linarith only [h]

theorem nonprincipal_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {N δ : ℝ} (hN : 0<N)
    (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    Integrable (fun t : ℝ => -logDeriv χ.LFunction (p t) * (N:ℂ)^(p t) * mellin δ (p t)) := by
  have hh (t : ℝ) : χ.LFunction (p t) ≠ 0 := by
    intro h
    have hX := (completion_zero_iff χ hGRH hχ hp (p t)).mpr
      ⟨by norm_num [p,mul_re],by norm_num [p,mul_re],h⟩
    have hE := GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH ⟨p t,hX⟩
    change (p t).re=1/2 at hE
    simp [p,mul_re] at hE
  have hAna : AnalyticOnNhd ℂ χ.LFunction univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hP : Continuous (fun t : ℝ => p t) := by unfold p; fun_prop
  have hC := GBLinnikMajorAnalyticLogDerivCont.negLogDeriv_continuous hP (fun _ => hAna _ (mem_univ _)) hh
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  apply contour_quarter_integrable hN hq hδ₀ hδ₁ (fun t => -logDeriv χ.LFunction (p t)) ?_ (meas hδ₁ hN _ hC)
  intro t
  rw [norm_neg]
  have h := nonprincipal_left_norm χ hχ hp hGRH t
  change ‖logDeriv χ.LFunction (p t)‖ ≤ _ at h
  unfold rowBudget at h
  linarith only [h]

theorem principal_integrable (hGRH : rightNonvanishing) {N δ : ℝ}
    (hN : 0<N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    Integrable (fun t : ℝ => G₁ (p t) * (N:ℂ)^(p t) * mellin δ (p t)) := by
  have hh (t : ℝ) : F₁ (p t) ≠ 0 := by
    intro h
    have hx := (F₁_zero_iff (show 0<(p t).re by simp [p,mul_re])).mp h
    obtain ⟨r,hr⟩ := (xi_zeros_are_nontrivial_zeros _).mp hx
    have he := xi_zero_re hGRH r
    rw [← hr] at he
    simp [p,mul_re] at he
  have hP : Continuous (fun t : ℝ => p t) := by unfold p; fun_prop
  have hpole (t : ℝ) : p t-1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [p,mul_re,sub_re] at he
  have hCont : Continuous (fun t : ℝ => G₁ (p t)) := by
    unfold G₁
    apply Continuous.add
    · exact GBLinnikMajorAnalyticLogDerivCont.negLogDeriv_continuous hP
        (fun _ => F₁_entire _ (mem_univ _)) hh
    · exact continuous_const.div (hP.sub continuous_const) hpole
  apply contour_quarter_integrable hN (q:=1) le_rfl hδ₀ hδ₁
    (fun t => G₁ (p t)) ?_ (meas hδ₁ hN _ hCont)
  intro t
  have h := principal_left_norm hGRH t
  change ‖G₁ (p t)‖ ≤ _ at h
  unfold rowBudget at h
  norm_num at h ⊢
  linarith only [h]

end GBLinnikSelbergQuarterActual
#print axioms GBLinnikSelbergQuarterActual.nonprincipal_error
#print axioms GBLinnikSelbergQuarterActual.principal_error
