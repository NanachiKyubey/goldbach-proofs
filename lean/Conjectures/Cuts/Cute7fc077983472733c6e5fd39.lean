import Mathlib

-- child 1 zh: 冻结的 Chebyshev psi 绝对值上界，附加已由 10^8 ≤ x1 蕴含的冗余条件。
-- child 1 en: The frozen absolute Chebyshev psi bound, plus a redundant condition already implied by 10^8 ≤ x1.
-- child 2 zh: 同一上界，附加 0 ≤ x1 的冗余条件。
-- child 2 en: Same upper bound, plus the redundant condition 0 ≤ x1.

theorem Conjectures.Cuts.Cute7fc077983472733c6e5fd39
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (8 : ℕ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ 0 ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hxlo hxhi
  exact (h₁ x hxlo hxhi).1
