import Mathlib
-- child 1 zh: 小 x3 区间内的同一不等式
-- child 1 en: same inequality for small x3
-- child 2 zh: 大 x3 区间内的同一不等式
-- child 2 en: same inequality for large x3
set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut9ec03ac2e7dd6dc5bfdf0e4e (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 / 5 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x3 ≤ (1000000 : ℕ) → Even x3 → ((3 / 10 : ℝ) + x1) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card) (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 / 5 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (1000000 : ℕ) < x3 → Even x3 → ((3 / 10 : ℝ) + x1) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 / 5 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 → ((3 / 10 : ℝ) + x1) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card) := by
  obtain ⟨a1, ha1pos, ha1lt, b1, hb1⟩ := h₁
  obtain ⟨a2, ha2pos, ha2lt, b2, hb2⟩ := h₂
  refine ⟨min a1 a2, lt_min ha1pos ha2pos, lt_of_le_of_lt (min_le_left a1 a2) ha1lt, max b1 b2, ?_⟩
  intro x3 hx3 hev
  by_cases hle : x3 ≤ (1000000 : ℕ)
  · have h := hb1 x3 (le_trans (le_max_left b1 b2) hx3) hle hev
    have h' : ((3 / 10 : ℝ) + min a1 a2) ≤ ((3 / 10 : ℝ) + a1) := by linarith [min_le_left a1 a2]
    exact le_trans (mul_le_mul_of_nonneg_right h' (by positivity)) h
  · have h := hb2 x3 (le_trans (le_max_right b1 b2) hx3) (not_le.mp hle) hev
    have h' : ((3 / 10 : ℝ) + min a1 a2) ≤ ((3 / 10 : ℝ) + a2) := by linarith [min_le_right a1 a2]
    exact le_trans (mul_le_mul_of_nonneg_right h' (by positivity)) h
