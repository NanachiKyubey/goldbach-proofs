import GBLinnikSelbergMellinInverse
import GBLinnikWeilDirichletPrime
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Complex Set MeasureTheory Filter
noncomputable section
namespace GBLinnikSelbergMellinPrime
open GBLinnikSelbergMellinTransform GBLinnikSelbergMellinInverse
open GBLinnikWeilDirichletPrime GBLinnikWeilPrimeBridge

def kernel (N δ : ℝ) (z : ℂ) : ℂ := (N:ℂ)^z * GBLinnikSelbergMellinIBP.mellin δ z

lemma kernel_integrable {N δ σ : ℝ} (hN : 0<N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1)
    (hσ : 1/4≤σ) :
    Integrable (fun t => kernel N δ (s σ t)) := by
  have h := vertical_kernel_integrable hδ₀ hδ₁ hσ
  have hM : StronglyMeasurable (fun t => kernel N δ (s σ t)) := by
    have hP : Continuous (s σ) := by unfold s; fun_prop
    have : NeZero (N:ℂ) := ⟨ofReal_ne_zero.mpr hN.ne'⟩
    unfold kernel
    exact ((continuous_const_cpow (N:ℂ)).comp hP).stronglyMeasurable.mul (GBLinnikSelbergMellinMeasurable.mellin_stronglyMeasurable hδ₁ (s σ) hP)
  apply (h.norm.const_mul (N^σ)).mono' hM.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [kernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN,re_s]
    exact le_rfl

lemma inverse_term {q : ℕ} (χ : DirichletCharacter ℂ q) {N δ σ : ℝ} (hN : 0<N)
    (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (hσ : 1/4≤σ) (n : ℕ) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, ((c χ n*Real.exp (-σ*Real.log (n+1))) *
      e (Real.log (n+1)) t) * kernel N δ (s σ t)) =
        c χ n * weight δ (((n+1:ℕ):ℝ)/N) := by
  let x : ℝ := ((n+1:ℕ):ℝ)/N
  have hn : (0:ℝ) < (n+1:ℕ) := by positivity
  have hx : 0<x := by unfold x; positivity
  have he (t : ℝ) :
      ((c χ n*Real.exp (-σ*Real.log (n+1))) * e (Real.log (n+1)) t) * kernel N δ (s σ t) =
        c χ n * ((x:ℂ)^(-s σ t) * GBLinnikSelbergMellinIBP.mellin δ (s σ t)) := by
    rw [← term_shift, LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← Complex.cpow_neg]
    unfold kernel
    have hpow : (x:ℂ)^(-s σ t) = (((n+1:ℕ):ℂ)^(-s σ t))*(N:ℂ)^(s σ t) := by
      unfold x
      rw [ofReal_div, div_eq_mul_inv, ← ofReal_inv, mul_cpow_ofReal_nonneg hn.le (inv_nonneg.mpr hN.le),
        ofReal_inv, inv_cpow_ofReal_nonneg hN.le, ofReal_natCast]
      simp only [cpow_neg, inv_inv]
    rw [hpow]
    change (c χ n*(((n+1:ℕ):ℂ)^(-s σ t)))*_=_ 
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hcomm (a b : ℂ) (k : ℝ) : k • (a*b) = a*(k • b) := by simp [Algebra.smul_def]; ring
  rw [hcomm]
  have hI := invert hδ₀ hδ₁ hσ hx
  exact congrArg (c χ n * ·) hI

theorem right_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N δ σ : ℝ} (hN : 0<N)
    (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (hσ : 1<σ) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, -logDeriv χ.LFunction (s σ t)*kernel N δ (s σ t)) =
      ∑' n : ℕ, c χ n * weight δ (((n+1:ℕ):ℝ)/N) := by
  let A (n : ℕ) := c χ n*Real.exp (-σ*Real.log (n+1))
  let F (n : ℕ) (t : ℝ) := A n * e (Real.log (n+1)) t * kernel N δ (s σ t)
  have hK := kernel_integrable hN hδ₀ hδ₁ (show 1/4≤σ by linarith)
  have hm (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖A n‖ * ‖kernel N δ (s σ t)‖ := by
    simp [F,norm_e]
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
  have he (t : ℝ) : ∑' n, F n t = -logDeriv χ.LFunction (s σ t)*kernel N δ (s σ t) := by
    unfold F A
    rw [tsum_mul_right,euler_logDeriv χ hσ]
    unfold logDeriv
    simp only [Pi.div_apply]
    ring
  simp_rw [← he]
  rw [← integral_tsum_of_summable_integral_norm hf hs]
  simp only [Algebra.smul_def]
  rw [← tsum_mul_left]
  exact tsum_congr (fun n => inverse_term χ hN hδ₀ hδ₁ (by linarith) n)

theorem right_line_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N δ : ℝ} (hN : 0<N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) {σ : ℝ} (hσ : 1<σ) :
    Integrable (fun t : ℝ => -logDeriv χ.LFunction (s σ t)*kernel N δ (s σ t)) := by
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
  have hK : Integrable (fun t : ℝ => kernel N δ (s σ t)) := kernel_integrable hN hδ₀ hδ₁ (by linarith)
  simp_rw [← he]
  apply (hK.norm.const_mul (∑' n, ‖A n‖)).mono' (hF.aestronglyMeasurable.mul hK.aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  simp only [Pi.mul_apply,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hh : Summable (fun n => ‖F n t‖) := by simpa only [hf] using ha
  simpa only [hf] using norm_tsum_le_tsum_norm hh

end GBLinnikSelbergMellinPrime
#print axioms GBLinnikSelbergMellinPrime.right_line

#print axioms GBLinnikSelbergMellinPrime.right_line_integrable
