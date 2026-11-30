import Mathlib
import Conjectures.Cuts.Task16e69cc98eb5e79078b13618

theorem Conjectures.Cuts.Task39895fb7294b6d0ad3497467 :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (6 : ℕ) ≤ x1) := by
  intro x1 hlo hhi
  exact ⟨Conjectures.Cuts.Task16e69cc98eb5e79078b13618 x1 hlo hhi, hlo⟩
