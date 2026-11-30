import Mathlib

-- Halving the von Mangoldt error window 10^11 <= x1 <= 10^12 at 3*10^11. Every constant on the
-- right-hand side is kept verbatim, so the parent follows from the two halves by a case split.
-- Source: frozen statement of L-goldbach-cut-9735a555a6e03c94a8c560af.
-- child 1 zh: 10^11 <= x1 <= 3*10^11 段上的 von Mangoldt 显式误差界。
-- child 1 en: Explicit von Mangoldt error bound on 10^11 <= x1 <= 3*10^11.
-- child 2 zh: 3*10^11 <= x1 <= 10^12 段上的 von Mangoldt 显式误差界。
-- child 2 en: Explicit von Mangoldt error bound on 3*10^11 <= x1 <= 10^12.

theorem Conjectures.Cuts.Cut3b22adb4ae58ce87c9a6d448
    (h₁ : (∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (300000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1))
    (h₂ : (∀ (x1 : ℕ), (300000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1)) :
    (∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  intro x1 a0 a1
  by_cases h : x1 ≤ 300000000000
  · exact h₁ x1 a0 h
  · exact h₂ x1 (le_of_lt (not_le.mp h)) a1
