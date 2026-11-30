import Mathlib

/-!
Monotonicity of the shifted double logarithm (cut L-goldbach-cut-983ce94d8e99a3773c774388).

For `x >= 22026 > 1` the inner logarithm is positive, `Real.log` is monotone on the
positives and, since the constant `2964e-9` is nonnegative, `2964e-9 / log x` is
antitone in `x` on that range.  Hence `log (log x) - 2964e-9 / log x` is monotone
in `x`, which is exactly the statement below (no estimates beyond `22026 > 1`).
-/

namespace Conjectures.Cuts.Task983ce94d8e99a3773c774388_aux

/-- The shifted double logarithm is monotone on `[22026, ∞)`. -/
lemma shifted_loglog_mono {x1 x2 : ℝ} (hx1 : (22026 : ℝ) ≤ x1) (h12 : x1 ≤ x2) :
    Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤
      Real.log (Real.log x2) - 2964e-9 / Real.log x2 := by
  have hx1pos : (0 : ℝ) < x1 := by linarith
  have hx2pos : (0 : ℝ) < x2 := by linarith
  have hl1 : 0 < Real.log x1 := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log x2 := Real.log_pos (by linarith)
  have hlog : Real.log x1 ≤ Real.log x2 := Real.log_le_log hx1pos h12
  have houter : Real.log (Real.log x1) ≤ Real.log (Real.log x2) := Real.log_le_log hl1 hlog
  have hdiv : 2964e-9 / Real.log x2 ≤ 2964e-9 / Real.log x1 :=
    div_le_div_of_nonneg_left (by norm_num) hl1 hlog
  linarith

end Conjectures.Cuts.Task983ce94d8e99a3773c774388_aux

theorem Conjectures.Cuts.Task983ce94d8e99a3773c774388 :
    ∀ (x1 x2 : ℝ), (22026 : ℝ) ≤ x1 → x1 ≤ x2 →
      Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤
        Real.log (Real.log x2) - 2964e-9 / Real.log x2 := by
  intro x1 x2 hx1 h12
  exact Conjectures.Cuts.Task983ce94d8e99a3773c774388_aux.shifted_loglog_mono hx1 h12
