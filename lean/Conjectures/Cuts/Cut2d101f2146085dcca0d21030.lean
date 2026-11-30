import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- child 1 zh: 小行数：存在常数 C，使行数不超过 1000 的每个布尔矩阵都满足结论。
-- child 1 en: Small row count: there is a constant C such that every Boolean matrix with at most 1000 rows
-- satisfies the conclusion.
-- child 2 zh: 大行数：存在常数 C，使行数大于 1000 的每个布尔矩阵都满足结论。
-- child 2 en: Large row count: there is a constant C such that every Boolean matrix with more than 1000 rows
-- satisfies the conclusion.

theorem Conjectures.Cuts.Cut2d101f2146085dcca0d21030
    (h₁ : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → m ≤ (1000 : ℕ) → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) → 1 ≤ M.rank → ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ), (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧ (m : ℝ) * n ≤ (A.card : ℝ) * B.card * Real.rpow 2 (C * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)))
    (h₂ : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → (1000 : ℕ) < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) → 1 ≤ M.rank → ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ), (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧ (m : ℝ) * n ≤ (A.card : ℝ) * B.card * Real.rpow 2 (C * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ))) :
    (∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) → 1 ≤ M.rank → ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ), (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧ (m : ℝ) * n ≤ (A.card : ℝ) * B.card * Real.rpow 2 (C * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ))) := by
  obtain ⟨C1, hC1, h1⟩ := h₁
  obtain ⟨C2, hC2, h2⟩ := h₂
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left C1 C2), ?_⟩
  intro m n M hm hn hb hr
  have hrk0 : (0 : ℝ) ≤ Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg M.rank) _
  by_cases hB : m ≤ (1000 : ℕ)
  · obtain ⟨A, B, v, hrect, hbound⟩ := h1 m n M hm hB hn hb hr
    refine ⟨A, B, v, hrect, ?_⟩
    have hexp : C1 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ) ≤ max C1 C2 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C1 C2) hrk0
    have hrp : Real.rpow 2 (C1 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) ≤ Real.rpow 2 (max C1 C2 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrp (by positivity))
  · obtain ⟨A, B, v, hrect, hbound⟩ := h2 m n M hm (Nat.lt_of_not_ge hB) hn hb hr
    refine ⟨A, B, v, hrect, ?_⟩
    have hexp : C2 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ) ≤ max C1 C2 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right C1 C2) hrk0
    have hrp : Real.rpow 2 (C2 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) ≤ Real.rpow 2 (max C1 C2 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans hbound (mul_le_mul_of_nonneg_left hrp (by positivity))
