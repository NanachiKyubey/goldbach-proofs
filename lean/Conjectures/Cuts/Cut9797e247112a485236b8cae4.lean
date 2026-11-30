import Mathlib

-- child 1 zh: 冻结的 Chebyshev psi 下界，附加已由 10^6 ≤ x1 蕴含的冗余条件。
-- child 1 en: The frozen Chebyshev psi lower bound, plus a redundant condition already implied by 10^6 ≤ x1.
-- child 2 zh: 同一下界，附加 0 ≤ x1 的冗余条件。
-- child 2 en: Same lower bound, plus the redundant condition 0 ≤ x1.

theorem Conjectures.Cuts.Cut9797e247112a485236b8cae4
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (10 : ℝ) ^ (6 : ℕ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ 0 ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hxlo hxhi
  exact (h₁ x hxlo hxhi).1
