import Mathlib

-- child 1 zh: 在 50000000000 ≤ x ≤ 75000000000 上证明同一 ψ 误差界。
-- child 1 en: Prove the same psi error bound for 50000000000 <= x <= 75000000000.
-- child 2 zh: 在 75000000000 < x ≤ 10^11 上证明同一 ψ 误差界。
-- child 2 en: Prove the same psi error bound for 75000000000 < x <= 10^11.

theorem Conjectures.Cuts.Cutf879c5cbc0ce5e69587085be
    (h₁ : ∀ (x1 : ℕ), (50000000000 : ℕ) ≤ x1 → x1 ≤ (75000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1)
    (h₂ : ∀ (x1 : ℕ), (75000000000 : ℕ) < x1 → x1 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) :
    (∀ (x1 : ℕ), (50000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  intro x1 hxlo hxhi
  by_cases hcut : x1 ≤ 75000000000
  · exact h₁ x1 hxlo hcut
  · exact h₂ x1 (Nat.lt_of_not_ge hcut) hxhi
