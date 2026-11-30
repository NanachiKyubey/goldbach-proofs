import Mathlib
import Conjectures.Cuts.Task9d6da43c0f7be862d412495e

theorem Conjectures.Cuts.Taska1248a6739ff03b25f2e5ef3 : (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hxLower hxUpper
  have hLower : ((99091458 : ℕ) : ℝ) ≤ x := le_trans (by norm_num) hxLower
  have hUpper : x ≤ ((2000684034 : ℕ) : ℝ) := hxUpper.trans (by norm_num)
  have h := PsiWalk9d6da43c.Cert.mainRange x hLower hUpper
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x))
