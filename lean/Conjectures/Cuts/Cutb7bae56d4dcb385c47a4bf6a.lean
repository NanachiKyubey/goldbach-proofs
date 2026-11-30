import Mathlib

-- Cut for L-log-rank-cut-fcc6f6a936379f7c4b92b444 (module Conjectures.Cuts.Cutb7bae56d4dcb385c47a4bf6a).
-- child 1 zh: 大子矩阵：在稀疏假设（二倍 1 的总数不超过 x3*x4）与秩界之下，存在行列集合
--            x14、x15 达到面积下界 x3*x4 <= |x14|*|x15|*2^(x1*x2^0.49999)。只主张规模。
-- child 1 en: Large submatrix: under the sparsity hypothesis (twice the number of ones is at most
--            x3*x4) and the rank bound, some row/column sets x14, x15 meet the area bound
--            x3*x4 <= |x14|*|x15|*2^(x1*x2^0.49999). Size only.
-- child 2 zh: 单色性：任何已经达到该面积界的行列集合，都存在常数 x16 使其上所有元素等于 x16。
-- child 2 en: Monochromaticity: every row/column set already meeting that area bound carries a
--            constant x16 with all of its entries equal to x16.
-- The parent picks the sets first, then reads off the colour.

theorem Conjectures.Cuts.Cutb7bae56d4dcb385c47a4bf6a
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 + (1 : ℕ) → (2 : ℝ) * ∑ x13 : Fin x3, ∑ x14 : Fin x4, x10 x13 x14 ≤ (↑x3 : ℝ) * (↑x4 : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)), (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 + (1 : ℕ) → (2 : ℝ) * ∑ x13 : Fin x3, ∑ x14 : Fin x4, x10 x13 x14 ≤ (↑x3 : ℝ) * (↑x4 : ℝ) → ∀ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)), (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16)) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 + (1 : ℕ) → (2 : ℝ) * ∑ x13 : Fin x3, ∑ x14 : Fin x4, x10 x13 x14 ≤ (↑x3 : ℝ) * (↑x4 : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ)) := by
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro x2 x3 x4 h1000 hx3 hx4 hb3 hb4 x10 hbin hrank hsparse
  obtain ⟨w14, w15, hC⟩ :=
    h₁ 1 (by norm_num) x2 x3 x4 h1000 hx3 hx4 hb3 hb4 x10 hbin hrank hsparse
  obtain ⟨w16, hA⟩ :=
    h₂ 1 (by norm_num) x2 x3 x4 h1000 hx3 hx4 hb3 hb4 x10 hbin hrank hsparse w14 w15 hC
  exact ⟨w14, w15, w16, hA, hC⟩
