import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：存在阈值，使不超过 1000 的每个 x2（不小于阈值）都满足结论的其余条件。
-- child 1 en: Small range: there is a threshold beyond which every x2 at most 1000 satisfies
-- the remaining conditions of the conclusion.
-- child 2 zh: 大范围：存在阈值，使大于 1000 的每个 x2（不小于阈值）都满足结论的其余条件。
-- child 2 en: Large range: there is a threshold beyond which every x2 above 1000 satisfies
-- the remaining conditions of the conclusion.

theorem Conjectures.Cuts.Cutdc0865bba41ae67e0f04e4e5
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → (8 : ℕ) < x2 → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → (8 : ℕ) < x2 → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (8 : ℕ) < x2 → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card) := by
  obtain ⟨N1, h1⟩ := h₁
  obtain ⟨N2, h2⟩ := h₂
  refine ⟨max N1 N2, ?_⟩
  intro x2 hx
  by_cases hB : x2 ≤ (1000 : ℕ)
  · exact h1 x2 (le_trans (le_max_left N1 N2) hx) hB
  · exact h2 x2 (le_trans (le_max_right N1 N2) hx) (by omega)
