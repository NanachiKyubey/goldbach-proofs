import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

-- child 1 zh: 小范围：存在阈值，使不超过 1000 的每个 x2（不小于阈值）都满足结论的其余条件。
-- child 1 en: Small range: there is a threshold beyond which every x2 at most 1000 satisfies
-- the remaining conditions of the conclusion.
-- child 2 zh: 大范围：存在阈值，使大于 1000 的每个 x2（不小于阈值）都满足结论的其余条件。
-- child 2 en: Large range: there is a threshold beyond which every x2 above 1000 satisfies
-- the remaining conditions of the conclusion.

theorem Conjectures.Cuts.Cut1814ad6a812676dd52b5163c
    (h₁ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, x2 ≤ (1000 : ℕ) → Even x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ {x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6) ∧ x6 + (x2 - (2 : ℕ) ^ x5 - x6) ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x2 - (2 : ℕ) ^ x5 - x6))}.card = (0 : ℕ)}.card < {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card ∧ (0 : ℕ) ≤ x2)
    (h₂ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000 : ℕ) < x2 → Even x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ {x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6) ∧ x6 + (x2 - (2 : ℕ) ^ x5 - x6) ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x2 - (2 : ℕ) ^ x5 - x6))}.card = (0 : ℕ)}.card < {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card ∧ (0 : ℕ) ≤ x2) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ {x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6) ∧ x6 + (x2 - (2 : ℕ) ^ x5 - x6) ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x2 - (2 : ℕ) ^ x5 - x6))}.card = (0 : ℕ)}.card < {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card ∧ (0 : ℕ) ≤ x2) := by
  obtain ⟨N1, h1⟩ := h₁
  obtain ⟨N2, h2⟩ := h₂
  refine ⟨max N1 N2, ?_⟩
  intro x2 hx
  by_cases hB : x2 ≤ (1000 : ℕ)
  · exact h1 x2 (le_trans (le_max_left N1 N2) hx) hB
  · exact h2 x2 (le_trans (le_max_right N1 N2) hx) (by omega)
