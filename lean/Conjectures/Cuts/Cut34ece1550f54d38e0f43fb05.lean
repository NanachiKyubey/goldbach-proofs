import Mathlib

-- child 1 zh: 冻结的 Chebyshev psi 上界，附加下界条件（已由 10^10 ≤ x1 蕴含）。
-- child 1 en: The frozen Chebyshev psi upper bound, plus a lower-bound condition already implied by 10^10 ≤ x1.
-- child 2 zh: 同一上界，附加 0 ≤ x1 的冗余条件。
-- child 2 en: Same upper bound, plus the redundant condition 0 ≤ x1.

theorem Conjectures.Cuts.Cut34ece1550f54d38e0f43fb05
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ 0 ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hxlo hxhi
  exact (h₁ x hxlo hxhi).1
