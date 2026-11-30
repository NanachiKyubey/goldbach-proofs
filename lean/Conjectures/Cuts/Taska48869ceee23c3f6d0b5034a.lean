import Mathlib.Tactic.NormNum
import Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed

theorem Conjectures.Cuts.Taska48869ceee23c3f6d0b5034a : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x hlo hhi
  exact ⟨Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed x hlo hhi,
    (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ (9 : ℕ)).trans hlo⟩
