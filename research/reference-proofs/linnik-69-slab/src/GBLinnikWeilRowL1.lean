import GBLinnikWeilDecompAssembly
import GBLinnikWeilLogIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Complex MeasureTheory
open scoped FourierTransform
namespace GBLinnikWeilRowL1
open GBLinnikWeilDecompAssembly
open GBLinnikWeilDigammaPair
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardBridge
open GBLinnikMajorAnalyticHadamardInputs GBLinnikWeilWeightedRow
noncomputable section

lemma row_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Continuous (fun t : ℝ => (logDeriv (completion χ) (point (5/2) t)).re/Real.pi) := by
  have hD := completion_differentiable χ hχ
  have hA := hD.differentiableOn.analyticOnNhd isOpen_univ
  have hC := hA.contDiff (n := (1 : WithTop ℕ∞))
  have hp : Continuous (point (5/2)) := by unfold point; fun_prop
  have hz (t : ℝ) : completion χ (point (5/2) t) ≠ 0 := by
    have hr : 1 ≤ (point (5/2) t).re := by simp [point]; norm_num
    exact mul_ne_zero (factor_nonzero _) (χ.completedLFunction_ne_zero_of_one_le_re (Or.inl hχ) hr)
  apply Continuous.div_const
  apply Complex.continuous_re.comp
  simp only [logDeriv_apply]
  exact ((hC.continuous_deriv_one).comp hp).div (hD.continuous.comp hp) hz

lemma log_weight_q_le (q : ℕ) [NeZero q] (t : ℝ) :
    (Real.log ((q:ℝ)*(|t|+4))+1)/(2*Real.pi) ≤
      ((Real.log (q:ℝ)+Real.log 2+1)/(2*Real.pi)) +
      (1/(2*Real.pi))*B 2 1 t := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht : 0 < |t|/2+2 := by positivity
  have hlog : 0 ≤ Real.log (|t|/2+2) := Real.log_nonneg (by linarith [abs_nonneg t])
  rw [Real.log_mul hq.ne' (by positivity), show |t|+4 = 2*(|t|/2+2) by ring,
    Real.log_mul (by norm_num) ht.ne']
  unfold B
  norm_num
  have hp := Real.pi_pos
  field_simp
  norm_num at *
  have hlog' : 0 ≤ Real.log ((|t|+4)/2) := Real.log_nonneg (by linarith [abs_nonneg t])
  linarith

lemma row_product {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (J : ℝ → ℂ) (hJ : Integrable J) (hW : Integrable (fun t => ‖J t‖ * B 2 1 t)) :
    Integrable (fun t => ‖J t‖*((logDeriv (completion χ) (point (5/2) t)).re/Real.pi)) := by
  let M : ℝ := (Real.log (q:ℝ)+Real.log 2+1)/(2*Real.pi)
  let R (t : ℝ) : ℝ := (logDeriv (completion χ) (point (5/2) t)).re/Real.pi
  let _ : Countable (zeros χ) := zeros_countable χ hχ hp hGRH
  have hR (t : ℝ) : 0 ≤ R t := by
    have h := actual_dirichlet_poisson_row χ hχ hp hGRH (σ := (5/2:ℝ)) (by norm_num) t
    unfold R
    rw [← h.tsum_eq]
    apply tsum_nonneg
    intro i
    positivity
  refine ((hJ.norm.mul_const M).add (hW.mul_const (1/(2*Real.pi)))).mono' ?_ ?_
  · exact hJ.aestronglyMeasurable.norm.mul (row_continuous χ hχ).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    change ‖‖J t‖*R t‖ ≤ ‖J t‖*M + (‖J t‖*B 2 1 t)*(1/(2*Real.pi))
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hR t))]
    have hU := completion_row_upper χ hχ t
    have hU' : R t ≤ (Real.log ((q:ℝ)*(|t|+4))+1)/(2*Real.pi) := by
      unfold R
      apply (div_le_div_iff₀ Real.pi_pos (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right hU Real.pi_pos.le]
    calc
      _ ≤ ‖J t‖*(M+(1/(2*Real.pi))*B 2 1 t) :=
        mul_le_mul_of_nonneg_left (hU'.trans (log_weight_q_le q t)) (norm_nonneg _)
      _ = _ := by ring

#print axioms row_product
end
end GBLinnikWeilRowL1
