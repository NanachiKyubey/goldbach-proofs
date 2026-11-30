import Mathlib

-- child 1 zh: 小范围：存在统一阈值，使不超过 1000 的每个偶数 x3 在固定常数 1/10 下满足中央粗糙候选集的占比下界。
-- child 1 en: Small range: below the cutoff 1000 every even x3 meets the central fifth-rough density bound with the fixed constant 1/10.
-- child 2 zh: 大范围：存在统一阈值，使超过 1000 的每个偶数 x3 在同一个固定常数 1/10 下满足同一下界。
-- child 2 en: Large range: above the cutoff 1000 every even x3 meets the same bound with the same fixed constant 1/10.

theorem Conjectures.Cuts.Cute2a66d6a3176aadda40f8cdf
    (h₁ : ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x3 ≤ 1000 → Even x3 → ((3 / 10 : ℝ) + 1 / 10) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card)
    (h₂ : ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → 1000 < x3 → Even x3 → ((3 / 10 : ℝ) + 1 / 10) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 / 5 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 → ((3 / 10 : ℝ) + x1) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card) := by
  obtain ⟨N1, h1⟩ := h₁
  obtain ⟨N2, h2⟩ := h₂
  refine ⟨(1 / 10 : ℝ), by norm_num, by norm_num, max N1 N2, ?_⟩
  intro x3 hx heven
  by_cases hcut : x3 ≤ 1000
  · exact h1 x3 (le_trans (le_max_left N1 N2) hx) hcut heven
  · exact h2 x3 (le_trans (le_max_right N1 N2) hx) (not_le.mp hcut) heven
