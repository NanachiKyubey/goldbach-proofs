import Mathlib

-- child 1 zh: ψ 误差在 [10^11, 5·10^11] 上不超过 0.94√x。
-- child 1 en: On [10^11, 5*10^11] the psi error stays at most 0.94 sqrt(x).
-- child 2 zh: ψ 误差在 [5·10^11, 10^12] 上不超过 0.94√x。
-- child 2 en: On [5*10^11, 10^12] the psi error stays at most 0.94 sqrt(x).
theorem Conjectures.Cuts.Cut247f73b20ca26662288ede1f
    (h₁ : ∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1)
    (h₂ : ∀ (x1 : ℕ), (500000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1)
    : (∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ 500000000000
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
