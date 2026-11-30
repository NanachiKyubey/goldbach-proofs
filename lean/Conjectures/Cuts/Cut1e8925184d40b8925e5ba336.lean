import Mathlib

-- child 1 zh: x2 被 3 整除的目标类上，素数对计数的正比例下界成立。
-- child 1 en: On the class x2 divisible by 3, the positive-proportion prime-pair lower bound holds.
-- child 2 zh: x2 不被 3 整除的目标类上，同一下界成立。
-- child 2 en: On the other class, x2 not divisible by 3, the same lower bound holds.
theorem Conjectures.Cuts.Cut1e8925184d40b8925e5ba336
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000000 : ℕ) < x2 → Even x2 → x2 % (3 : ℕ) = (0 : ℕ) → (9 / 10 : ℝ) * (((∏' (x6 : ℕ), if Nat.Prime x6 ∧ (2 : ℕ) < x6 then (1 : ℝ) - (1 : ℝ) / (↑x6 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x6 ∈ x2.primeFactors with (2 : ℕ) < x6, (↑x6 - (1 : ℝ)) / (↑x6 - (2 : ℝ))) * ↑x2 / Real.log ↑x2 ^ (2 : ℕ)) ≤ ↑{x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ x2 ≤ (4 : ℕ) * x6 ∧ (4 : ℕ) * x6 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x6)}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000000 : ℕ) < x2 → Even x2 → x2 % (3 : ℕ) ≠ (0 : ℕ) → (9 / 10 : ℝ) * (((∏' (x6 : ℕ), if Nat.Prime x6 ∧ (2 : ℕ) < x6 then (1 : ℝ) - (1 : ℝ) / (↑x6 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x6 ∈ x2.primeFactors with (2 : ℕ) < x6, (↑x6 - (1 : ℝ)) / (↑x6 - (2 : ℝ))) * ↑x2 / Real.log ↑x2 ^ (2 : ℕ)) ≤ ↑{x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ x2 ≤ (4 : ℕ) * x6 ∧ (4 : ℕ) * x6 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x6)}.card)
    : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000000 : ℕ) < x2 → Even x2 → (9 / 10 : ℝ) * (((∏' (x6 : ℕ), if Nat.Prime x6 ∧ (2 : ℕ) < x6 then (1 : ℝ) - (1 : ℝ) / (↑x6 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x6 ∈ x2.primeFactors with (2 : ℕ) < x6, (↑x6 - (1 : ℝ)) / (↑x6 - (2 : ℝ))) * ↑x2 / Real.log ↑x2 ^ (2 : ℕ)) ≤ ↑{x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ x2 ≤ (4 : ℕ) * x6 ∧ (4 : ℕ) * x6 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x6)}.card) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hN hgt heven
  by_cases hcut : x2 % 3 = 0
  · exact hN₁ x2 (le_trans (le_max_left _ _) hN) hgt heven hcut
  · exact hN₂ x2 (le_trans (le_max_right _ _) hN) hgt heven hcut
