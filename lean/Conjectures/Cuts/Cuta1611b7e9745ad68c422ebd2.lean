import Mathlib

-- child 1 zh: 偶指标区（x2 能写成 2k）：此时 2*x2^6 被 4 整除，筛法的模数结构与奇指标区不同，需要单独处理。
-- child 1 en: Even index regime (x2 is of the form 2k): then 2*x2^6 is divisible by 4, so the modulus structure of the sieve differs from the odd index regime and it has to be handled on its own.
-- child 2 zh: 奇指标区（x2 不能写成 2k）：此时 2*x2^6 恰为 2 模 4，余项处理走另一条路线。
-- child 2 en: Odd index regime (x2 is not of the form 2k): then 2*x2^6 is exactly 2 modulo 4 and the remainder treatment takes the other route.
--
-- The cut is on the parity of the index x2, not on the exponent or on the target 2*x2^6
-- itself: the two pieces cover every index, and one case split on the parity recombines
-- them. Each piece is the frozen statement with one extra parity hypothesis, so the
-- threshold is the maximum of the two piece thresholds and the statement is unchanged.

theorem Conjectures.Cuts.Cuta1611b7e9745ad68c422ebd2
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (∃ k, x2 = 2 * k) →
      ∃ (x4 x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x4 ≠ x5)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ¬(∃ k, x2 = 2 * k) →
      ∃ (x4 x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x4 ≠ x5) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 →
      ∃ (x4 x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x4 ≠ x5) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hx2
  by_cases hEven : ∃ k, x2 = 2 * k
  · exact hN₁ x2 (le_trans (le_max_left _ _) hx2) hEven
  · exact hN₂ x2 (le_trans (le_max_right _ _) hx2) hEven
