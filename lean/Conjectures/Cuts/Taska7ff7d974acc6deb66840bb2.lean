import Conjectures.Cuts.Task9d6da43c0f7be862d412495e

-- The published interval certificate of kewang0622 gives the absolute error bound.
theorem Conjectures.Cuts.Taska7ff7d974acc6deb66840bb2 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x hxLower hxUpper
  have hLower : ((99091458 : ℕ) : ℝ) ≤ x := le_trans (by norm_num) hxLower
  have hUpper : x ≤ ((2000684034 : ℕ) : ℝ) := hxUpper.trans (by norm_num)
  have h := PsiWalk9d6da43c.Cert.mainRange x hLower hUpper
  have hb : |Chebyshev.psi x - x| ≤ 0.94 * √x :=
    h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x))
  exact (abs_le.mp hb).1
