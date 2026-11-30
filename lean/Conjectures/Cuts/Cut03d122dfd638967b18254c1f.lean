import Mathlib

-- child 1 zh: 冻结的 Chebyshev psi 上界，附加严格下界条件（已由 10^8 < x1 蕴含）。
-- child 1 en: The frozen Chebyshev psi upper bound, plus a strict lower-bound condition already implied by 10^8 < x1.
-- child 2 zh: 同一上界，附加 0 ≤ x1 的冗余条件。
-- child 2 en: Same upper bound, plus the redundant condition 0 ≤ x1.

theorem Conjectures.Cuts.Cut03d122dfd638967b18254c1f
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (8 : ℕ) < x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ 0 ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hxlo hxhi
  exact (h₁ x hxlo hxhi).1
