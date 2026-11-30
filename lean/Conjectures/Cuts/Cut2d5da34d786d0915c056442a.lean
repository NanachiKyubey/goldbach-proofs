import Mathlib

-- child 1 zh: 短窗口前沿（X^(7/120+ε) ≤ H < X^(1/3)）上同一条对数幂例外上界。
-- child 1 en: The same logarithmic power saving on the frontier of short windows, X^(7/120+ε) ≤ H < X^(1/3).
-- child 2 zh: 中等短窗口（X^(1/3) ≤ H < √X）上同一条对数幂例外上界。
-- child 2 en: The same logarithmic power saving on medium short windows, X^(1/3) ≤ H < √X.
-- 父命题按 √X 把窗口分成两段；本剪裁继续把短窗口在 X^(1/3) 处一分为二，
-- 使最困难的 7/120 ≤ 指数 < 1/3 前沿区间与可用区间二阶矩计数的中等区间
-- 各自成为独立闭合命题。

theorem Conjectures.Cuts.Cut2d5da34d786d0915c056442a
    (h1 : ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 3 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4)
    (h2 : ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑x7 : ℝ) ^ (1 / 3 : ℝ) ≤ (↑x8 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) :
    (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro x1 x2 hx2 x4
  obtain ⟨C1, hC1, X1, hX1⟩ := h1 x1 x2 hx2 x4
  obtain ⟨C2, hC2, X2, hX2⟩ := h2 x1 x2 hx2 x4
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left C1 C2), ?_⟩
  refine ⟨max X1 X2, ?_⟩
  intro x7 x8 hx7 hx8 hpow x12 x13 x14 hq hqle hlt1 hlt2 hcop1 hcop2 hsqrt
  have hbase : (0 : ℝ) < 1 + Real.log (↑x7 : ℝ) := by
    rcases Nat.eq_zero_or_pos x7 with h0 | hpos
    · subst h0
      rw [Nat.cast_zero, Real.log_zero]
      norm_num
    · have h1x : (1 : ℝ) ≤ (↑x7 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hpos)
      have hlog0 := Real.log_nonneg h1x
      linarith
  have hDpos : (0 : ℝ) < ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4 := pow_pos hbase x4
  have hx8nonneg : (0 : ℝ) ≤ (↑x8 : ℝ) := Nat.cast_nonneg x8
  by_cases hcut : (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 3 : ℝ)
  · have hb := hX1 x7 x8 (le_trans (le_max_left X1 X2) hx7) hx8 hpow x12 x13 x14 hq hqle hlt1 hlt2 hcop1 hcop2 hsqrt hcut
    refine le_trans hb ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hx8nonneg) hDpos.le
  · have hcut' : (↑x7 : ℝ) ^ (1 / 3 : ℝ) ≤ (↑x8 : ℝ) := le_of_not_gt hcut
    have hb := hX2 x7 x8 (le_trans (le_max_right X1 X2) hx7) hx8 hpow x12 x13 x14 hq hqle hlt1 hlt2 hcop1 hcop2 hsqrt hcut'
    refine le_trans hb ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hx8nonneg) hDpos.le
