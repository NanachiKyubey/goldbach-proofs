import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- child 1 zh: 小行数：存在常数，使行数不超过 1000 的每个布尔矩阵都满足结论。
-- child 1 en: Small row count: there is a constant such that every Boolean matrix with at most 1000 rows
-- satisfies the conclusion.
-- child 2 zh: 大行数：存在常数，使行数大于 1000 的每个布尔矩阵都满足结论。
-- child 2 en: Large row count: there is a constant such that every Boolean matrix with more than 1000 rows
-- satisfies the conclusion.

theorem Conjectures.Cuts.Cutf8a69c36d27aa4e493cad1f0
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → x2 ≤ (1000 : ℕ) → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x9 : Finset (Fin x2)) (x10 : Finset (Fin x3)) (x11 : ℝ), (x11 = (0 : ℝ) ∨ x11 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x12 ∈ x9.product x10 | x4 x12.1 x12.2 ≠ x11}.card ≤ x9.card * x10.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x9.card : ℝ) * (↑x10.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x9 : Finset (Fin x2)) (x10 : Finset (Fin x3)) (x11 : ℝ), (x11 = (0 : ℝ) ∨ x11 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x12 ∈ x9.product x10 | x4 x12.1 x12.2 ≠ x11}.card ≤ x9.card * x10.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x9.card : ℝ) * (↑x10.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x9 : Finset (Fin x2)) (x10 : Finset (Fin x3)) (x11 : ℝ), (x11 = (0 : ℝ) ∨ x11 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x12 ∈ x9.product x10 | x4 x12.1 x12.2 ≠ x11}.card ≤ x9.card * x10.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x9.card : ℝ) * (↑x10.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨N1, hN1, h1⟩ := h₁
  obtain ⟨N2, hN2, h2⟩ := h₂
  refine ⟨max N1 N2, lt_of_lt_of_le hN1 (le_max_left N1 N2), ?_⟩
  intro x2 x3 x4 hx2 hx3 hb hr
  have hrk0 : (0 : ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _
  by_cases hB : x2 ≤ (1000 : ℕ)
  · obtain ⟨x9, x10, x11, hv, hcard, hbound⟩ := h1 x2 x3 x4 hx2 hB hx3 hb hr
    refine ⟨x9, x10, x11, hv, hcard, ?_⟩
    have hexp : N1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤ max N1 N2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left N1 N2) hrk0
    have hrp : Real.rpow (2 : ℝ) (N1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤ Real.rpow (2 : ℝ) (max N1 N2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrp (by positivity))
  · obtain ⟨x9, x10, x11, hv, hcard, hbound⟩ := h2 x2 x3 x4 hx2 (Nat.lt_of_not_ge hB) hx3 hb hr
    refine ⟨x9, x10, x11, hv, hcard, ?_⟩
    have hexp : N2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤ max N1 N2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right N1 N2) hrk0
    have hrp : Real.rpow (2 : ℝ) (N2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤ Real.rpow (2 : ℝ) (max N1 N2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrp (by positivity))
