import Mathlib

-- child 1 zh: 长度 k < 2 的有限初始段上例外计数被常数吸收（基数估计直接可证）。
-- child 1 en: On the finite initial segment k < 2 the exception count is absorbed by a constant.
-- child 2 zh: 长度 k ≥ 2 的尾部保留完整区间解析核。
-- child 2 en: The tail k ≥ 2 keeps the full-range analytic core.

theorem Conjectures.Cuts.Cutace1dfb5b550958101d9d0e4
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), x10 < 2 → ↑{x11 ∈ {x11 ∈ Finset.range (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1} | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card ≤ x9 * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8))
    (h₂ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), 2 ≤ x10 → ↑{x11 ∈ {x11 ∈ Finset.range (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1} | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card ≤ x9 * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8)) :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), ↑{x11 ∈ {x11 ∈ Finset.range (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1} | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card ≤ x9 * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8) := by
  classical
  intro x1 hx1 x3 hx3 hc2 hc3 hd
  obtain ⟨d1, C1, hd1, hd1u, hC1, T1⟩ := h₁ x1 hx1 x3 hx3 hc2 hc3 hd
  obtain ⟨d2, C2, hd2, hd2u, hC2, T2⟩ := h₂ x1 hx1 x3 hx3 hc2 hc3 hd
  refine ⟨min d1 d2, C1 + C2, lt_min hd1 hd2, lt_of_le_of_lt (min_le_left d1 d2) hd1u, by linarith, ?_⟩
  intro k
  rcases lt_or_ge k 2 with hk | hk
  · have hb := T1 k hk
    have hSnn : (0 : ℝ) ≤ ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card := by positivity
    have hexp : (1 : ℝ) - d1 ≤ (1 : ℝ) - min d1 d2 := by linarith [min_le_left d1 d2]
    have e1 : ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - d1) ≤ ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - min d1 d2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - min d1 d2) :=
      Real.rpow_nonneg (by linarith) _
    calc (↑{x11 ∈ {x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1} | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card : ℝ) ≤ C1 * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - d1) := hb
      _ ≤ C1 * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - min d1 d2) := mul_le_mul_of_nonneg_left e1 (le_of_lt hC1)
      _ ≤ (C1 + C2) * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - min d1 d2) := mul_le_mul_of_nonneg_right (by linarith) hnn
  · have hb := T2 k hk
    have hSnn : (0 : ℝ) ≤ ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card := by positivity
    have hexp : (1 : ℝ) - d2 ≤ (1 : ℝ) - min d1 d2 := by linarith [min_le_right d1 d2]
    have e1 : ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - d2) ≤ ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - min d1 d2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - min d1 d2) :=
      Real.rpow_nonneg (by linarith) _
    calc (↑{x11 ∈ {x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1} | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card : ℝ) ≤ C2 * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - d2) := hb
      _ ≤ C2 * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - min d1 d2) := mul_le_mul_of_nonneg_left e1 (le_of_lt hC2)
      _ ≤ (C1 + C2) * ((1 : ℝ) + ↑{x11 ∈ Finset.range (x1 ^ k) | (∀ x12 < k, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < k, x12 + (1 : ℕ) < k → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - min d1 d2) := mul_le_mul_of_nonneg_right (by linarith) hnn
