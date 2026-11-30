import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：存在常数与阈值，使不超过 1000000 的每个 x4（不小于 1 与阈值）都满足结论。
-- child 1 en: Small range: there are constants and a threshold such that every x4 at most 1000000
-- (and at least 1 and the threshold) satisfies the conclusion.
-- child 2 zh: 大范围：存在常数与阈值，使大于 1000000 的每个 x4（不小于 1 与阈值）都满足结论。
-- child 2 en: Large range: there are constants and a threshold such that every x4 above 1000000
-- (and at least 1 and the threshold) satisfies the conclusion.

theorem Conjectures.Cuts.Cut6942ef58b6eabc3414b0a4f5
    (h₁ : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), (1 : ℕ) ≤ x3 ∧ ∀ (x4 : ℕ), x3 ≤ x4 → x4 ≤ (1000000 : ℕ) → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | (1 : ℕ) ≤ x6 ∧ ¬∃ x7 ∈ Finset.range ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) - x7) ∧ ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1))
    (h₂ : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), (1 : ℕ) ≤ x3 ∧ ∀ (x4 : ℕ), x3 ≤ x4 → (1000000 : ℕ) < x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | (1 : ℕ) ≤ x6 ∧ ¬∃ x7 ∈ Finset.range ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) - x7) ∧ ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) :
    (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | (1 : ℕ) ≤ x6 ∧ ¬∃ x7 ∈ Finset.range ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) - x7) ∧ ((6 : ℕ) * x6 ^ (3 : ℕ) + (4 : ℕ) - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  obtain ⟨a1, a2, ha1, ha1', ha2, a3, ha3, ha⟩ := h₁
  obtain ⟨b1, b2, hb1, hb1', hb2, b3, hb3, hb⟩ := h₂
  refine ⟨min a1 b1, max a2 b2, ?_, ?_, ?_, max a3 b3, ?_⟩
  · exact lt_min ha1 hb1
  · exact lt_of_le_of_lt (min_le_left a1 b1) ha1'
  · exact lt_of_lt_of_le ha2 (le_max_left a2 b2)
  · intro x4 hx
    have h1 : (1 : ℕ) ≤ x4 := le_trans ha3 (le_trans (le_max_left a3 b3) hx)
    have hx1 : (1 : ℝ) ≤ (x4 : ℝ) := by exact Nat.cast_le (α := ℝ).mpr h1
    by_cases hB : x4 ≤ (1000000 : ℕ)
    · have h := ha x4 (le_trans (le_max_left a3 b3) hx) hB
      have hp : (0 : ℝ) ≤ (x4 : ℝ) ^ ((1 : ℝ) - a1) :=
        Real.rpow_nonneg (Nat.cast_nonneg x4) ((1 : ℝ) - a1)
      have hexp : (1 : ℝ) - a1 ≤ (1 : ℝ) - min a1 b1 := by linarith [min_le_left a1 b1]
      have hmono : (x4 : ℝ) ^ ((1 : ℝ) - a1) ≤ (x4 : ℝ) ^ ((1 : ℝ) - min a1 b1) :=
        Real.rpow_le_rpow_of_exponent_le hx1 hexp
      exact le_trans h (le_trans
        (mul_le_mul_of_nonneg_right (le_max_left a2 b2) hp)
        (mul_le_mul_of_nonneg_left hmono (le_trans (le_of_lt ha2) (le_max_left a2 b2))))
    · have h := hb x4 (le_trans (le_max_right a3 b3) hx) (by omega)
      have hp : (0 : ℝ) ≤ (x4 : ℝ) ^ ((1 : ℝ) - b1) :=
        Real.rpow_nonneg (Nat.cast_nonneg x4) ((1 : ℝ) - b1)
      have hexp : (1 : ℝ) - b1 ≤ (1 : ℝ) - min a1 b1 := by linarith [min_le_right a1 b1]
      have hmono : (x4 : ℝ) ^ ((1 : ℝ) - b1) ≤ (x4 : ℝ) ^ ((1 : ℝ) - min a1 b1) :=
        Real.rpow_le_rpow_of_exponent_le hx1 hexp
      exact le_trans h (le_trans
        (mul_le_mul_of_nonneg_right (le_max_right a2 b2) hp)
        (mul_le_mul_of_nonneg_left hmono (le_trans (le_of_lt ha2) (le_max_left a2 b2))))
