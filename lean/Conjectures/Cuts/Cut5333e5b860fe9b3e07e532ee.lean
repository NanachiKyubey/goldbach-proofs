import Mathlib

-- child 1 zh: 有限段 x2 不超过一百万，比例上界成立。
-- child 1 en: Finite range up to one million, the proportion bound holds.
-- child 2 zh: 大段 x2 超过一百万，同一比例上界成立。
-- child 2 en: Large range above one million, the same proportion bound holds.

theorem Conjectures.Cuts.Cut5333e5b860fe9b3e07e532ee
    (h1 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → Even x2 → ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x5) = (3 : ℕ) ∧ ¬Squarefree (x2 - x5)}.card ≤ (1 / 100 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card)
    (h2 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000000 : ℕ) < x2 → Even x2 → ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x5) = (3 : ℕ) ∧ ¬Squarefree (x2 - x5)}.card ≤ (1 / 100 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x5) = (3 : ℕ) ∧ ¬Squarefree (x2 - x5)}.card ≤ (1 / 100 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card) := by
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  refine ⟨max n1 n2, ?_⟩
  intro x2 hx hev
  by_cases h : x2 ≤ (1000000 : ℕ)
  · exact h1 x2 (le_trans (le_max_left n1 n2) hx) h hev
  · exact h2 x2 (le_trans (le_max_right n1 n2) hx) (by omega) hev
