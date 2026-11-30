import Mathlib

-- child 1 zh: 在 N0 ≤ n ≤ 10^12 的有限区间上，倍增区间左半段非对称带陈素数对例外数保持幂节省。
-- child 1 en: On the finite range N0 <= n <= 10^12 the asymmetric-band two-Chen exception count stays power-sparse.
-- child 2 zh: 在 n ≥ 10^12 的解析尾段上，同一幂节省估计成立。
-- child 2 en: On the analytic tail n >= 10^12 the same power-sparse exception bound holds.

theorem Conjectures.Cuts.Cut8b1d42b73c30485d17c6f34b
    (h₁ : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → x4 ≤ (10 : ℕ) ^ (12 : ℕ) → ↑{x6 ∈ Finset.Icc x4 (x4 + x4 / (2 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ x7 ^ (3 : ℕ) ≤ x6 ^ (2 : ℕ) ∧ x6 ≤ x7 ^ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1))
    (h₂ : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → (10 : ℕ) ^ (12 : ℕ) ≤ x4 → ↑{x6 ∈ Finset.Icc x4 (x4 + x4 / (2 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ x7 ^ (3 : ℕ) ≤ x6 ^ (2 : ℕ) ∧ x6 ≤ x7 ^ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) :
    (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc x4 (x4 + x4 / (2 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ x7 ^ (3 : ℕ) ≤ x6 ^ (2 : ℕ) ∧ x6 ≤ x7 ^ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  obtain ⟨e1, C1, he1, he1', hC1, N1, hN1⟩ := h₁
  obtain ⟨e2, C2, he2, he2', hC2, N2, hN2⟩ := h₂
  refine ⟨min e1 e2, max C1 C2, lt_min he1 he2, lt_of_le_of_lt (min_le_left e1 e2) he1',
    lt_of_lt_of_le hC1 (le_max_left C1 C2), max (max N1 N2) 1, ?_⟩
  intro x hx
  have hxN : max N1 N2 ≤ x := le_trans (le_max_left (max N1 N2) 1) hx
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans (le_max_right (max N1 N2) 1) hx
  have hCpos : (0 : ℝ) ≤ max C1 C2 := le_trans hC1.le (le_max_left C1 C2)
  by_cases h : x ≤ (10 : ℕ) ^ (12 : ℕ)
  · have hN := hN1 x (le_trans (le_max_left N1 N2) hxN) h
    have hExp : (x : ℝ) ^ ((1 : ℝ) - e1) ≤ (x : ℝ) ^ ((1 : ℝ) - min e1 e2) := by
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have hle : min e1 e2 ≤ e1 := min_le_left e1 e2
      linarith
    refine le_trans hN ?_
    exact mul_le_mul (le_max_left C1 C2) hExp (Real.rpow_nonneg (Nat.cast_nonneg x) _) hCpos
  · have hMx : (10 : ℕ) ^ (12 : ℕ) ≤ x := le_of_lt (lt_of_not_ge h)
    have hN := hN2 x (le_trans (le_max_right N1 N2) hxN) hMx
    have hExp : (x : ℝ) ^ ((1 : ℝ) - e2) ≤ (x : ℝ) ^ ((1 : ℝ) - min e1 e2) := by
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have hle : min e1 e2 ≤ e2 := min_le_right e1 e2
      linarith
    refine le_trans hN ?_
    exact mul_le_mul (le_max_right C1 C2) hExp (Real.rpow_nonneg (Nat.cast_nonneg x) _) hCpos
