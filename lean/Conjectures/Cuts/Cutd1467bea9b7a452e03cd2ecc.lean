import Mathlib

-- Two-block split of the finite-window certification for the Chebyshev error with the published 0.94 constant.
-- The low block can be settled from the published zero tables in short windows,
-- the top block from the explicit formula with a short zero sum; the blocks are then pasted together.
-- child 1 zh: 在 8e9 到 1e11 的窗口上核验该误差界，可用已发表的零点表分段完成。
-- child 1 en: Certify the same error bound on the window from 8e9 to 1e11, reachable from published zero tables.
-- child 2 zh: 在 1e11 到 1e12 的窗口上核验同一误差界，这一段留给显式公式加短零和。
-- child 2 en: Certify the same bound on the window from 1e11 to 1e12, left to the explicit formula with a short zero sum.

theorem Conjectures.Cuts.Cutd1467bea9b7a452e03cd2ecc
    (h₁ : ∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1)
    (h₂ : ∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) :
    (∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  intro x h8 h12
  by_cases h : x ≤ (10 : ℕ) ^ (11 : ℕ)
  · exact h₁ x h8 h
  · push Not at h
    exact h₂ x (le_of_lt h) h12
