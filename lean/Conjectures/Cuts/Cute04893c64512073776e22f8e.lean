import Mathlib

-- child 1 zh: 网格低段 [8·10^9, 5·10^10] 上，ψ 的偏离不超过 2√x。
-- child 1 en: On the low grid range [8*10^9, 5*10^10] the psi deviation stays at most 2 sqrt(x).
-- child 2 zh: 网格高段 [5·10^10, 10^12] 上，同一偏离界成立。
-- child 2 en: On the high grid range [5*10^10, 10^12] the same deviation bound holds.
theorem Conjectures.Cuts.Cute04893c64512073776e22f8e
    (h₁ : ∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (50000000000 : ℕ) → (1024 : ℕ) ∣ x1 - (8000000000 : ℕ) → |∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - ↑x1| ≤ (2 : ℝ) * √↑x1)
    (h₂ : ∀ (x1 : ℕ), (50000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x1 - (8000000000 : ℕ) → |∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - ↑x1| ≤ (2 : ℝ) * √↑x1)
    : (∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x1 - (8000000000 : ℕ) → |∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - ↑x1| ≤ (2 : ℝ) * √↑x1) := by
  intro x hx hx' hdvd
  by_cases hcut : x ≤ 50000000000
  · exact h₁ x hx hcut hdvd
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx' hdvd
