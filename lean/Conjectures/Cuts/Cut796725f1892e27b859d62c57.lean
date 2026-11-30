import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 二倍区间的两倍下界：x3 至少为 2 时，二倍区间 (x3, 2·x3] 内的孪生对数目
-- 至少为 2 乘以 x3 除以对数的平方。
-- child 1 en: Twice the dyadic lower bound: once x3 is at least 2, the number of twin pairs in
-- (x3, 2 x3] is at least 2 times x3 over squared log.
-- child 2 zh: 权重非负：x3 至少为 2 时，x3 除以对数的平方非负，因此可以把常数从 2 压到 1。
-- child 2 en: Weight nonnegativity: once x3 is at least 2, x3 over squared log is nonnegative,
-- so the constant can be pushed down from 2 to 1.

theorem Conjectures.Cuts.Cut796725f1892e27b859d62c57
    (h₁ : ∀ (x3 : ℕ), 2 ≤ x3 →
      2 * (↑x3 / Real.log ↑x3 ^ (2 : ℕ)) ≤
        ↑{x5 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card)
    (h₂ : ∀ (x3 : ℕ), 2 ≤ x3 → 0 ≤ ↑x3 / Real.log ↑x3 ^ (2 : ℕ)) :
    (∃ (x1 : ℕ) (x2 : ℝ), (1 : ℝ) ≤ x2 ∧ ∀ (x3 : ℕ), x1 ≤ x3 → x2 * (↑x3 / Real.log ↑x3 ^ (2 : ℕ)) ≤ ↑{x5 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  refine ⟨2, 1, by norm_num, ?_⟩
  intro x3 hx
  have hw := h₂ x3 hx
  have hcard := h₁ x3 hx
  calc 1 * (↑x3 / Real.log ↑x3 ^ (2 : ℕ))
      = 1 * (↑x3 / Real.log ↑x3 ^ (2 : ℕ)) := rfl
    _ ≤ 2 * (↑x3 / Real.log ↑x3 ^ (2 : ℕ)) := by
        have hle := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hw
        linarith
    _ ≤ ↑{x5 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card := hcard
