import Mathlib

-- child 1 zh: 短目标窗（窗口长度至多 x7 的 2/3 次幂）下的同一条例外界。
-- child 1 en: The same exceptional bound restricted to short target windows, of length at most the two-thirds power of x7.
-- child 2 zh: 长目标窗（窗口长度大于 x7 的 2/3 次幂）下的同一条例外界。
-- child 2 en: The same exceptional bound restricted to long target windows, of length above the two-thirds power of x7.

theorem Conjectures.Cuts.Cutaf4fa9f45b6ffa19a626cc3a
    (hshort : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) ≤ (↑x7 : ℝ) ^ ((2 : ℝ) / 3 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4))
    (hlong : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ ((2 : ℝ) / 3 : ℝ) < (↑x8 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro x1 hx1 hx1' x4
  obtain ⟨c1, hc1, N1, hN1⟩ := hshort x1 hx1 hx1' x4
  obtain ⟨c2, hc2, N2, hN2⟩ := hlong x1 hx1 hx1' x4
  refine ⟨max c1 c2, lt_max_of_lt_left hc1, max N1 N2, ?_⟩
  intro x7 x8 hx7 hx8 hpow hsqrt
  have hlog : (0 : ℝ) ≤ Real.log (↑x7 : ℝ) := by
    rcases Nat.eq_zero_or_pos x7 with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hd : (0 : ℝ) < ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4 := pow_pos (by linarith) x4
  by_cases hs : (x8 : ℝ) ≤ (↑x7 : ℝ) ^ ((2 : ℝ) / 3 : ℝ)
  · have h := hN1 x7 x8 (le_trans (le_max_left _ _) hx7) hx8 hpow hsqrt hs
    exact le_trans h (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left c1 c2) (by positivity)) hd.le)
  · have hl : (↑x7 : ℝ) ^ ((2 : ℝ) / 3 : ℝ) < (x8 : ℝ) := lt_of_not_ge hs
    have h := hN2 x7 x8 (le_trans (le_max_right _ _) hx7) hx8 hpow hsqrt hl
    exact le_trans h (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right c1 c2) (by positivity)) hd.le)
