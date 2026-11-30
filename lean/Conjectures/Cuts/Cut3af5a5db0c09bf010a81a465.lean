import Mathlib

-- child 1 zh: 对任意 x1 大于 0，存在常数 c 大于 0，使得对一切自然数 m，区间 [4, m] 中哥德巴赫例外偶数的个数不超过 c 乘以 (m + 1) 的 (4/7 + x1) 次幂。
-- child 1 en: For every x1 greater than 0 there is a constant c greater than 0 such that for every natural number m, the number of Goldbach exceptional even numbers in [4, m] is at most c times (m + 1) raised to the power (4/7 + x1).
-- child 2 zh: 对任意 x1 大于 0 及任意自然数 x5 至少为 2，(x5 / 2 的整数商 + 1) 的 (4/7 + x1) 次幂不超过 x5 的 (4/7 + x1) 次幂。
-- child 2 en: For every x1 greater than 0 and every natural number x5 at least 2, the quantity (floor of x5 / 2, plus 1) raised to the power (4/7 + x1) is at most x5 raised to the power (4/7 + x1).

theorem Conjectures.Cuts.Cut3af5a5db0c09bf010a81a465
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (c : ℝ), (0 : ℝ) < c ∧ ∀ (m : ℕ),
      (↑{x7 ∈ Finset.Icc (4 : ℕ) m | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card : ℝ)
        ≤ c * ((↑m : ℝ) + (1 : ℝ)) ^ ((4 / 7 : ℝ) + x1))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x5 : ℕ), (2 : ℕ) ≤ x5 →
      ((↑(x5 / (2 : ℕ)) : ℝ) + (1 : ℝ)) ^ ((4 / 7 : ℝ) + x1) ≤ (↑x5 : ℝ) ^ ((4 / 7 : ℝ) + x1)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 ∈ Finset.Icc (4 : ℕ) (x5 / (2 : ℕ)) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1)) := by
  intro x1 hx1
  obtain ⟨c, hc, hm⟩ := h₁ x1 hx1
  refine ⟨c, 2, hc, ?_⟩
  intro x5 hx5
  have hA := hm (x5 / (2 : ℕ))
  have hB : c * ((↑(x5 / (2 : ℕ)) : ℝ) + (1 : ℝ)) ^ ((4 / 7 : ℝ) + x1)
      ≤ c * (↑x5 : ℝ) ^ ((4 / 7 : ℝ) + x1) :=
    mul_le_mul_of_nonneg_left (h₂ x1 hx1 x5 hx5) hc.le
  exact le_trans hA hB
