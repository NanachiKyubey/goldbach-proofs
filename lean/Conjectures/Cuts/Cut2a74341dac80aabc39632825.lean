import Mathlib

-- child 1 zh: 长度 k < 2 的有限初始段上禁邻数字族下半部分的例外数被常数吸收（可由基数估计直接证明）。
-- child 1 en: On the finite initial segment k < 2 the exception count for the lower half of the forbidden-neighbour family is absorbed by a constant.
-- child 2 zh: 长度 k ≥ 2 的尾部保留解析核。
-- child 2 en: The tail k >= 2 keeps the analytic core.

theorem Conjectures.Cuts.Cut2a74341dac80aabc39632825
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), x8 < 2 → ↑{x9 ∈ {x9 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6))
    (h₂ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), 2 ≤ x8 → ↑{x9 ∈ {x9 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6)) := by
  intro x1 hx1 x3 hx3 hc2
  obtain ⟨d1, C1, hd1, hd1u, hC1, T1⟩ := h₁ x1 hx1 x3 hx3 hc2
  obtain ⟨d2, C2, hd2, hd2u, hC2, T2⟩ := h₂ x1 hx1 x3 hx3 hc2
  refine ⟨min d1 d2, C1 + C2, lt_min hd1 hd2, lt_of_le_of_lt (min_le_left d1 d2) hd1u, by linarith, ?_⟩
  intro k
  rcases lt_or_ge k 2 with hk | hk
  · have hb := T1 k hk
    have hexp : (1 : ℝ) - d1 ≤ (1 : ℝ) - min d1 d2 := by linarith [min_le_left d1 d2]
    have e1 : ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - d1) ≤ ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - min d1 d2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - min d1 d2) := Real.rpow_nonneg (by linarith) _
    calc ↑({x9 ∈ {x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}).card ≤ C1 * ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - d1) := hb
      _ ≤ C1 * ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - min d1 d2) := mul_le_mul_of_nonneg_left e1 (le_of_lt hC1)
      _ ≤ (C1 + C2) * ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - min d1 d2) := mul_le_mul_of_nonneg_right (by linarith) hnn
  · have hb := T2 k hk
    have hexp : (1 : ℝ) - d2 ≤ (1 : ℝ) - min d1 d2 := by linarith [min_le_right d1 d2]
    have e1 : ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - d2) ≤ ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - min d1 d2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - min d1 d2) := Real.rpow_nonneg (by linarith) _
    calc ↑({x9 ∈ {x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}).card ≤ C2 * ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - d2) := hb
      _ ≤ C2 * ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - min d1 d2) := mul_le_mul_of_nonneg_left e1 (le_of_lt hC2)
      _ ≤ (C1 + C2) * ((1 : ℝ) + ↑({x9 ∈ Finset.range (x1 ^ k / (2 : ℕ)) | (∀ x10 < k, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < k, x10 + (1 : ℕ) < k → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}).card) ^ ((1 : ℝ) - min d1 d2) := mul_le_mul_of_nonneg_right (by linarith) hnn
