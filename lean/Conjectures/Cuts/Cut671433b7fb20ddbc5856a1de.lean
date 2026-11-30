import Mathlib

-- child 1 zh: 粗网格子族（1024 与 2048 都整除 x1 减 8000000000）：网格间距 2048 的那一族网格点上的 von Mangoldt 质量偏差界。
-- child 1 en: Coarse grid family (both 1024 and 2048 divide x1 minus 8000000000): the von Mangoldt mass discrepancy bound on the grid points of the family with spacing 2048.
-- child 2 zh: 细网格剩余族（1024 整除但 2048 不整除）：间距 1024 的网格点里剩下的那一族上的同一偏差界。
-- child 2 en: Fine grid remainder (1024 divides but 2048 does not): the same discrepancy bound on the remaining family of the grid with spacing 1024.
--
-- The cut is on the lattice of the grid itself, not on the size of the target: the frozen
-- statement asks for the von Mangoldt mass discrepancy at the points of the grid of
-- spacing 1024 that starts at 8000000000. Refining to the lattice of spacing 2048 splits
-- that grid into two interleaved families, and each family can be attacked on its own
-- with the shifted offset of the zero counting argument.

theorem Conjectures.Cuts.Cut671433b7fb20ddbc5856a1de
    (h₁ : ∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x1 - (8000000000 : ℕ) → (2048 : ℕ) ∣ x1 - (8000000000 : ℕ) → |∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - ↑x1| ≤ (2 : ℝ) * √↑x1)
    (h₂ : ∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x1 - (8000000000 : ℕ) → ¬((2048 : ℕ) ∣ x1 - (8000000000 : ℕ)) → |∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - ↑x1| ≤ (2 : ℝ) * √↑x1) :
    ∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x1 - (8000000000 : ℕ) → |∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - ↑x1| ≤ (2 : ℝ) * √↑x1 := by
  intro x1 hlo hhi hgrid
  by_cases hsplit : (2048 : ℕ) ∣ x1 - (8000000000 : ℕ)
  · exact h₁ x1 hlo hhi hgrid hsplit
  · exact h₂ x1 hlo hhi hgrid hsplit
