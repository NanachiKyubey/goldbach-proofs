import Mathlib

-- child 1 zh: 下段：10^14 ≤ x1 ≤ (1+√10)/2·10^14 时该 ψ 界成立。
-- child 1 en: Lower half of the finite window.
-- child 2 zh: 上段：(1+√10)/2·10^14 ≤ x1 时该 ψ 界成立。
-- child 2 en: Upper half of the finite window.

theorem Conjectures.Cuts.Cuta8908364f1a56260680a7ab4
    (h₁ : (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) * (1 + √(10 : ℝ)) / 2 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1))
    (h₂ : (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) * (1 + √(10 : ℝ)) / 2 ≤ x1 → (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h0 h15 hsqrt
  by_cases hM : x1 ≤ (10 : ℝ) ^ (14 : ℕ) * (1 + √(10 : ℝ)) / 2
  · exact h₁ x1 h0 hM h15 hsqrt
  · exact h₂ x1 (le_of_not_ge hM) h0 h15 hsqrt
