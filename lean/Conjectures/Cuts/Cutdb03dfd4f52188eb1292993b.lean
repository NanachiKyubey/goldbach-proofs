import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：存在常数与阈值，使不超过 20 的每个 x3（不小于阈值）都满足结论。
-- child 1 en: Small range: there are a constant and a threshold such that every x3 at most 20 (and at least the threshold) satisfies the bound.
-- child 2 zh: 大范围：存在常数与阈值，使大于 20 的每个 x3（不小于阈值）都满足结论。
-- child 2 en: Large range: there are a constant and a threshold such that every x3 above 20 (and at least the threshold) satisfies the bound.

theorem Conjectures.Cuts.Cutdb03dfd4f52188eb1292993b
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x3 ≤ (20 : ℕ) → x1 * ↑x3 ≤ ∑ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∑ x6 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), ∑ x7 ∈ Finset.range ((2 : ℕ) * x3), ∑ x8 ∈ Finset.range ((2 : ℕ) * x3), if Nat.Prime x7 ∧ Nat.Prime x8 ∧ x3 ≤ x7 + (2 : ℕ) ^ x5 ∧ x7 + (2 : ℕ) ^ x5 < (2 : ℕ) * x3 ∧ x7 + (2 : ℕ) ^ x5 = x8 + (2 : ℕ) ^ x6 then ↑(1 : ℕ) else (0 : ℝ))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (20 : ℕ) < x3 → x1 * ↑x3 ≤ ∑ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∑ x6 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), ∑ x7 ∈ Finset.range ((2 : ℕ) * x3), ∑ x8 ∈ Finset.range ((2 : ℕ) * x3), if Nat.Prime x7 ∧ Nat.Prime x8 ∧ x3 ≤ x7 + (2 : ℕ) ^ x5 ∧ x7 + (2 : ℕ) ^ x5 < (2 : ℕ) * x3 ∧ x7 + (2 : ℕ) ^ x5 = x8 + (2 : ℕ) ^ x6 then ↑(1 : ℕ) else (0 : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 ≤ ∑ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∑ x6 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), ∑ x7 ∈ Finset.range ((2 : ℕ) * x3), ∑ x8 ∈ Finset.range ((2 : ℕ) * x3), if Nat.Prime x7 ∧ Nat.Prime x8 ∧ x3 ≤ x7 + (2 : ℕ) ^ x5 ∧ x7 + (2 : ℕ) ^ x5 < (2 : ℕ) * x3 ∧ x7 + (2 : ℕ) ^ x5 = x8 + (2 : ℕ) ^ x6 then ↑(1 : ℕ) else (0 : ℝ)) := by
  obtain ⟨a1, ha1, T1, h1⟩ := h₁
  obtain ⟨a2, ha2, T2, h2⟩ := h₂
  refine ⟨min a1 a2, lt_min ha1 ha2, max T1 T2, ?_⟩
  intro x3 hx
  by_cases hB : x3 ≤ (20 : ℕ)
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left a1 a2) (Nat.cast_nonneg x3))
      (h1 x3 (le_trans (le_max_left T1 T2) hx) hB)
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right a1 a2) (Nat.cast_nonneg x3))
      (h2 x3 (le_trans (le_max_right T1 T2) hx) (by omega))
