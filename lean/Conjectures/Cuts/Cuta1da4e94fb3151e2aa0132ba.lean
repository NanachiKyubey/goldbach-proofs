import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 二倍区间的两倍下界：x2 至少为 2 时，二倍区间 (x2, 2·x2] 内的孪生对数目
-- 至少为 2 乘以 x2 除以对数的平方。
-- child 1 en: Twice the dyadic lower bound: once x2 is at least 2, the number of twin pairs in
-- (x2, 2 x2] is at least 2 times x2 over squared log.
-- child 2 zh: 权重非负：x2 至少为 2 时，x2 除以对数的平方非负，因此可以把常数从 2 压到 1。
-- child 2 en: Weight nonnegativity: once x2 is at least 2, x2 over squared log is nonnegative,
-- so the constant can be pushed down from 2 to 1.

theorem Conjectures.Cuts.Cuta1da4e94fb3151e2aa0132ba
    (h₁ : ∀ (x2 : ℕ), 2 ≤ x2 →
      2 * (↑x2 / Real.log ↑x2 ^ (2 : ℕ)) ≤
        ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card)
    (h₂ : ∀ (x2 : ℕ), 2 ≤ x2 → 0 ≤ ↑x2 / Real.log ↑x2 ^ (2 : ℕ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  refine ⟨2, ?_⟩
  intro x2 hx
  have hw := h₂ x2 hx
  have hcard := h₁ x2 hx
  calc ↑x2 / Real.log ↑x2 ^ (2 : ℕ)
      = 1 * (↑x2 / Real.log ↑x2 ^ (2 : ℕ)) := by ring
    _ ≤ 2 * (↑x2 / Real.log ↑x2 ^ (2 : ℕ)) := by
        have hle := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hw
        linarith
    _ ≤ ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card := hcard
