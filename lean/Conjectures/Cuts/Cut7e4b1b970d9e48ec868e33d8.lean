import Mathlib

-- child 1 zh: ψ 的单侧下界在 [10^6, 10^8] 上成立。
-- child 1 en: The one-sided lower bound for psi holds on [10^6, 10^8].
-- child 2 zh: ψ 的单侧下界在 [10^8, 10^10] 上成立。
-- child 2 en: The same lower bound holds on [10^8, 10^10].

theorem Conjectures.Cuts.Cut7e4b1b970d9e48ec868e33d8
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'

