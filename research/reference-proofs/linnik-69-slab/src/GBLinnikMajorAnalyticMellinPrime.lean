import GBLinnikMajorAnalyticGammaLaplace
import GBLinnikWeilDirichletPrime
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Complex Set MeasureTheory Filter
noncomputable section
namespace GBLinnikMajorAnalyticMellinPrime
open GBLinnikMajorAnalyticGammaLaplace GBLinnikWeilDirichletPrime GBLinnikWeilPrimeBridge

lemma K_nat_mul {z : ℂ} (hz : 0<z.re) (n : ℕ) (s₀ : ℂ) :
    K ((n+1:ℕ)*z) s₀ = ((n+1:ℕ):ℂ)^(-s₀) * K z s₀ := by
  have harg : (((n+1:ℕ):ℂ).arg) = 0 := by
    rw [← Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (by positivity)]
  have hza := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have h : (((n+1:ℕ):ℂ).arg)+z.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [harg,zero_add]
    exact ⟨by linarith [hza.1,Real.pi_pos], by linarith [hza.2,Real.pi_pos]⟩
  unfold K
  rw [Complex.mul_cpow h,mul_assoc]

lemma right_line_integral_term {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0<z.re) {σ : ℝ} (hσ : 0<σ) (n : ℕ) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, (c χ n*Real.exp (-σ*Real.log (n+1))) *
      e (Real.log (n+1)) t * K z (s σ t)) =
        c χ n*Complex.exp (-((n+1:ℕ):ℂ)*z) := by
  let z' := ((n+1:ℕ):ℂ)*z
  have hz' : 0<z'.re := by
    unfold z'
    rw [← Complex.ofReal_natCast,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    positivity
  have he (t : ℝ) :
      ((c χ n*Real.exp (-σ*Real.log (n+1))) * e (Real.log (n+1)) t) * K z (s σ t) =
        c χ n * K z' (s σ t) := by
    rw [← term_shift, LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
      div_eq_mul_inv, ← Complex.cpow_neg]
    unfold z'
    rw [K_nat_mul hz]
    change (c χ n*(((n+1:ℕ):ℂ)^(-s σ t)))*K z (s σ t) = _
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hcomm (a b : ℂ) (k : ℝ) : k • (a*b) = a*(k • b) := by simp [Algebra.smul_def]; ring
  rw [hcomm]
  have h := inverse_K hz' hσ
  change (1/(2*Real.pi):ℝ) • (∫ t : ℝ, K z' (s σ t))=Complex.exp (-z') at h
  rw [h]
  congr 1
  unfold z'
  ring_nf

/-- Identifies the actual prime-side Laplace series with its Mellin contour on
any line σ>1. The infinite series/integral interchange uses the absolute
Dirichlet series and the genuine complex-parameter Γ envelope. -/
theorem right_line_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0<z.re) {σ : ℝ} (hσ : 1<σ) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, -logDeriv χ.LFunction (s σ t)*K z (s σ t)) =
      ∑' n : ℕ, c χ n*Complex.exp (-((n+1:ℕ):ℂ)*z) := by
  let A (n : ℕ) := (c χ n*Real.exp (-σ*Real.log (n+1)))
  let F (n : ℕ) (t : ℝ) := A n * e (Real.log (n+1)) t * K z (s σ t)
  have hK : Integrable (fun t : ℝ => K z (s σ t)) := K_vertical_integrable hz (by linarith)
  have hm (n : ℕ) : ∀ t : ℝ, ‖F n t‖ = ‖A n‖ * ‖K z (s σ t)‖ := by
    intro t
    simp [F,norm_mul,norm_e]
  have hf (n : ℕ) : Integrable (F n) := by
    refine (hK.norm.const_mul ‖A n‖).mono' ?_ (Eventually.of_forall (fun t => (hm n t).le))
    have hc : Continuous (fun t : ℝ => A n * e (Real.log (n+1)) t) := by unfold e; fun_prop
    exact hc.aestronglyMeasurable.mul hK.aestronglyMeasurable
  have ha : Summable (fun n : ℕ => ‖A n‖) := by
    simpa only [A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
      absolute_series χ hσ
  have hs : Summable (fun n => ∫ t : ℝ, ‖F n t‖) := by
    simp_rw [hm,integral_const_mul]
    exact ha.mul_right _
  have he (t : ℝ) : ∑' n, F n t = -logDeriv χ.LFunction (s σ t)*K z (s σ t) := by
    unfold F A
    rw [tsum_mul_right]
    rw [euler_logDeriv χ hσ]
    unfold logDeriv
    simp only [Pi.div_apply]
    ring
  simp_rw [← he]
  rw [← integral_tsum_of_summable_integral_norm hf hs]
  simp only [Algebra.smul_def]
  rw [← tsum_mul_left]
  exact tsum_congr (fun n => right_line_integral_term χ hz (by linarith) n)

theorem right_line_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0<z.re) {σ : ℝ} (hσ : 1<σ) :
    Integrable (fun t : ℝ => -logDeriv χ.LFunction (s σ t)*K z (s σ t)) := by
  let A (n : ℕ) := (c χ n*Real.exp (-σ*Real.log (n+1)))
  let F (n : ℕ) (t : ℝ) := A n * e (Real.log (n+1)) t
  have hf n t : ‖F n t‖=‖A n‖ := by simp [F,norm_e]
  have ha : Summable (fun n : ℕ => ‖A n‖) := by
    simpa only [A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
      absolute_series χ hσ
  have hF : Continuous (fun t => ∑' n, F n t) :=
    continuous_tsum (fun n => by unfold F e; fun_prop) ha (fun n t => (hf n t).le)
  have he (t : ℝ) : (∑' n, F n t) = -logDeriv χ.LFunction (s σ t) := by
    unfold F A
    rw [euler_logDeriv χ hσ]
    simp only [logDeriv,Pi.div_apply,neg_div]
  have hK : Integrable (fun t : ℝ => K z (s σ t)) := K_vertical_integrable hz (by linarith)
  simp_rw [← he]
  apply (hK.norm.const_mul (∑' n, ‖A n‖)).mono' (hF.aestronglyMeasurable.mul hK.aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  simp only [Pi.mul_apply,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hh : Summable (fun n => ‖F n t‖) := by simpa only [hf] using ha
  simpa only [hf] using norm_tsum_le_tsum_norm hh

end GBLinnikMajorAnalyticMellinPrime
#print axioms GBLinnikMajorAnalyticMellinPrime.right_line_integral
#print axioms GBLinnikMajorAnalyticMellinPrime.right_line_integrable
