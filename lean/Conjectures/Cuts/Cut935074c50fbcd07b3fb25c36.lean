import Mathlib

-- child 1 zh: 前段 (10^8, 10^9] 上的显式 ψ 上界。
-- child 1 en: The explicit Chebyshev psi upper bound on the first half (10^8, 10^9].
-- child 2 zh: 后段 (10^9, 10^10] 上的显式 ψ 上界。
-- child 2 en: The same explicit Chebyshev psi upper bound on the second half (10^9, 10^10].

theorem Conjectures.Cuts.Cut935074c50fbcd07b3fb25c36
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 h8 h10
  by_cases hcut : x1 ≤ (10 : ℝ) ^ (9 : ℕ)
  · exact h1 x1 h8 hcut
  · exact h2 x1 (lt_of_not_ge hcut) h10
