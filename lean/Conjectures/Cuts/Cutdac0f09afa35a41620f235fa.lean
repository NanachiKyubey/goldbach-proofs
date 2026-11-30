import Mathlib

-- Cut for L-log-rank-cut-94dc913bddf27e54d7e5378d (module Conjectures.Cuts.Cutdac0f09afa35a41620f235fa).
-- child 1 zh: 大子矩阵存在性：在给定的指数预算下，总能找到行列集合 x11、x12，
--            使其面积达到 x2*x3*2^(x1*rank^0.49999) 的下界（只关心规模，不关心颜色）。
-- child 1 en: Existence of a large submatrix: some row set x11 and column set x12 reach the
--            area bound x2*x3*2^(x1*rank^0.49999). Only the size is claimed here, not the colouring.
-- child 2 zh: 近单色性：对任何已经达到该面积下界的行列集合，都存在 x13 ∈ (0, 1)，
--            使其失配数满足 4*(rank+1)*失配数 ≤ |x11|*|x12|。
-- child 2 en: Near-monochromaticity: for every row/column set already meeting that area bound there
--            is x13 in (0, 1) whose mismatch count satisfies 4*(rank+1)*mismatches <= |x11|*|x12|.
-- The parent glues them: pick the sets first, then colour them.

theorem Conjectures.Cuts.Cutdac0f09afa35a41620f235fa
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (2000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x9 : Fin x2) (x10 : Fin x3), x4 x9 x10 = (0 : ℝ) ∨ x4 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)), (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (2000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x9 : Fin x2) (x10 : Fin x3), x4 x9 x10 = (0 : ℝ) ∨ x4 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∀ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)), (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x4 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (0 : ℝ) < x1) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (2000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x9 : Fin x2) (x10 : Fin x3), x4 x9 x10 = (0 : ℝ) ∨ x4 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x4 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1 := by
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro x2 x3 x4 hx2 h1000 h2000 hx3 hbin hrank
  obtain ⟨w11, w12, hC⟩ := h₁ 1 (by norm_num) x2 x3 x4 hx2 h1000 h2000 hx3 hbin hrank
  obtain ⟨w13, hA, hB, hD⟩ :=
    h₂ 1 (by norm_num) x2 x3 x4 hx2 h1000 h2000 hx3 hbin hrank w11 w12 hC
  exact ⟨w11, w12, w13, hA, hB, hC, hD⟩
