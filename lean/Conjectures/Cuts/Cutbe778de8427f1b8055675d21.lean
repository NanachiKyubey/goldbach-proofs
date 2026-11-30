import Mathlib

-- child 1 zh: 在 N0 ≤ n ≤ 10^12 的有限区间上，该幂节省估计成立（有限段核验）。
-- child 1 en: The power-sparse bound holds on the finite range N0 <= n <= 10^12.
-- child 2 zh: 在 n ≥ 10^12 的解析尾段上，同一幂节省估计成立。
-- child 2 en: The same power-sparse bound holds on the analytic tail n >= 10^12.

theorem Conjectures.Cuts.Cutbe778de8427f1b8055675d21
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → ↑{x5 ∈ Finset.Icc (x3 / (2 : ℕ) + (1 : ℕ)) x3 | ¬∃ x6 ∈ Finset.range ((6 : ℕ) * x5 ^ (2 : ℕ) + (5 : ℕ)), (Nat.Prime x6 ∧ (x6 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x5 ^ (2 : ℕ) + (4 : ℕ) - x6) ∧ ((6 : ℕ) * x5 ^ (2 : ℕ) + (4 : ℕ) - x6 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ (1 / 2 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → ↑{x5 ∈ Finset.Icc (x3 / (2 : ℕ) + (1 : ℕ)) x3 | ¬∃ x6 ∈ Finset.range ((6 : ℕ) * x5 ^ (2 : ℕ) + (5 : ℕ)), (Nat.Prime x6 ∧ (x6 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x5 ^ (2 : ℕ) + (4 : ℕ) - x6) ∧ ((6 : ℕ) * x5 ^ (2 : ℕ) + (4 : ℕ) - x6 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ (1 / 2 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Icc (x3 / (2 : ℕ) + (1 : ℕ)) x3 | ¬∃ x6 ∈ Finset.range ((6 : ℕ) * x5 ^ (2 : ℕ) + (5 : ℕ)), (Nat.Prime x6 ∧ (x6 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x5 ^ (2 : ℕ) + (4 : ℕ) - x6) ∧ ((6 : ℕ) * x5 ^ (2 : ℕ) + (4 : ℕ) - x6 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ (1 / 2 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1)) := by
  obtain ⟨e1, he1pos, he1lt, N1, hN1⟩ := h₁
  obtain ⟨e2, he2pos, he2lt, N2, hN2⟩ := h₂
  refine ⟨min e1 e2, lt_min he1pos he2pos, lt_of_le_of_lt (min_le_left e1 e2) he1lt,
    max (max N1 N2) 1, ?_⟩
  intro x hx
  have hxN : max N1 N2 ≤ x := le_trans (le_max_left (max N1 N2) 1) hx
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans (le_max_right (max N1 N2) 1) hx
  by_cases h : x ≤ (10 : ℕ) ^ (12 : ℕ)
  · have hN := hN1 x (le_trans (le_max_left N1 N2) hxN) h
    refine le_trans hN ?_
    have hExp : (x : ℝ) ^ ((1 : ℝ) - e1) ≤ (x : ℝ) ^ ((1 : ℝ) - min e1 e2) := by
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have hle : min e1 e2 ≤ e1 := min_le_left e1 e2
      linarith
    exact mul_le_mul_of_nonneg_left hExp (by norm_num)
  · have hMx : (10 : ℕ) ^ (12 : ℕ) ≤ x := le_of_lt (lt_of_not_ge h)
    have hN := hN2 x (le_trans (le_max_right N1 N2) hxN) hMx
    refine le_trans hN ?_
    have hExp : (x : ℝ) ^ ((1 : ℝ) - e2) ≤ (x : ℝ) ^ ((1 : ℝ) - min e1 e2) := by
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have hle : min e1 e2 ≤ e2 := min_le_right e1 e2
      linarith
    exact mul_le_mul_of_nonneg_left hExp (by norm_num)
