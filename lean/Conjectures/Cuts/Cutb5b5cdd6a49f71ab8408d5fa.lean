import Mathlib

-- child 1 zh: 下半段 5·10^11 到 7.5·10^11 的 psi 误差界。
-- child 2 zh: 上半段 7.5·10^11 到 10^12 的同一误差界。

theorem Conjectures.Cuts.Cutb5b5cdd6a49f71ab8408d5fa
    (h₁ : ∀ (x1 : ℕ), (500000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → x1 ≤ (750000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1)
    (h₂ : ∀ (x1 : ℕ), (500000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → (750000000000 : ℕ) ≤ x1 → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) :
    (∀ (x1 : ℕ), (500000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  intro x1 h1 h2
  by_cases h : x1 ≤ (750000000000 : ℕ)
  · exact h₁ x1 h1 h2 h
  · have hge : (750000000000 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
