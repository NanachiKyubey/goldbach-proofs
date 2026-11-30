import Mathlib

namespace Conjectures.Cuts.Task4f287cf5bd4d66441faa7dae_aux

private lemma rewrite_step (x2 : ℝ) (x1 : ℕ) :
    x2 / (2 : ℝ) * (x1 : ℝ) / Real.log (x1 : ℝ) ^ (2 : ℕ) =
      x2 / (2 : ℝ) * ((x1 : ℝ) / Real.log (x1 : ℝ) ^ (2 : ℕ)) := by
  ring

private lemma factor_nonneg (x1 : ℕ) :
    0 ≤ (x1 : ℝ) / Real.log (x1 : ℝ) ^ (2 : ℕ) :=
  div_nonneg (Nat.cast_nonneg x1) (by positivity)

end Conjectures.Cuts.Task4f287cf5bd4d66441faa7dae_aux

theorem Conjectures.Cuts.Task4f287cf5bd4d66441faa7dae :
    ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 →
      x2 / (2 : ℝ) * ↑x1 / Real.log ↑x1 ^ (2 : ℕ) ≤
        x2 * (↑x1 / Real.log ↑x1 ^ (2 : ℕ)) := by
  intro x1 x2 hx2
  rw [Conjectures.Cuts.Task4f287cf5bd4d66441faa7dae_aux.rewrite_step]
  exact mul_le_mul_of_nonneg_right (by linarith)
    (Conjectures.Cuts.Task4f287cf5bd4d66441faa7dae_aux.factor_nonneg x1)
