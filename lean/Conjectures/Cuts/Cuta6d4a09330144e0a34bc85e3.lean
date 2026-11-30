import Mathlib

-- child 1 zh: 对 x > exp(100)，素数幂贡献 ψ(x) - θ(x) 不超过 (1 / 8000000) * x / log x（初等，可由 ExplicitPsiSubTheta 与指数泰勒界直接推出）。
-- child 1 en: For x > exp 100, the prime-power contribution psi x - theta x is at most (1 / 8000000) * x / log x (elementary).
-- child 2 zh: 在有限对数过渡段 exp(100) < x 且 log x ≤ 3000 上，|ψ(x) - x| ≤ 875e-9 * x / log x。
-- child 2 en: On the bounded-log transition range exp 100 < x with log x <= 3000, |psi x - x| <= 875e-9 * x / log x.
-- child 3 zh: 在渐近尾段 log x ≥ 3000 上，|ψ(x) - x| ≤ 875e-9 * x / log x（复用已有开放任务 L-goldbach-cut-ecd192f971c51a98131e4bec）。
-- child 3 en: On the asymptotic tail log x >= 3000, |psi x - x| <= 875e-9 * x / log x (reusing open task L-goldbach-cut-ecd192f971c51a98131e4bec).

theorem Conjectures.Cuts.Cuta6d4a09330144e0a34bc85e3
    (hDiff : ∀ (x : ℝ), Real.exp (100 : ℝ) < x →
      Chebyshev.psi x - Chebyshev.theta x ≤ (1 / 8000000 : ℝ) * x / Real.log x)
    (hMid : ∀ (x : ℝ), Real.exp (100 : ℝ) < x → Real.log x ≤ (3000 : ℝ) →
      |Chebyshev.psi x - x| ≤ 875e-9 * x / Real.log x)
    (hTail : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 →
      |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → |Chebyshev.theta x1 - x1| ≤ (1 / 1000000 : ℝ) * x1 / Real.log x1) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := lt_trans (Real.exp_pos 100) hx
  have hx2 : (2 : ℝ) < x := by
    have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have h2 : Real.exp 1 < Real.exp 100 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hlog : (100 : ℝ) < Real.log x := by
    rw [← Real.log_exp 100]
    exact Real.log_lt_log (Real.exp_pos 100) hx
  have hpsi : |Chebyshev.psi x - x| ≤ 875e-9 * x / Real.log x := by
    by_cases hle : Real.log x ≤ 3000
    · exact hMid x hx hle
    · exact hTail x hx2 (le_of_not_ge hle)
  have hpsi_lo : -(875e-9 * x / Real.log x) ≤ Chebyshev.psi x - x := (abs_le.mp hpsi).1
  have hpsi_hi : Chebyshev.psi x - x ≤ 875e-9 * x / Real.log x := (abs_le.mp hpsi).2
  have hdiff := hDiff x hx
  have hle_psi : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  have hpos : (0 : ℝ) ≤ x / Real.log x := div_nonneg hx0.le (by linarith)
  rw [abs_le]
  constructor
  · have h1 : (1 / 1000000 : ℝ) * x / Real.log x =
        875e-9 * x / Real.log x + (1 / 8000000 : ℝ) * x / Real.log x := by ring
    linarith
  · have h1 : 875e-9 * x / Real.log x ≤ (1 / 1000000 : ℝ) * x / Real.log x := by
      have : (875e-9 : ℝ) * (x / Real.log x) ≤ (1 / 1000000 : ℝ) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right (by norm_num) hpos
      simpa [mul_div_assoc] using this
    linarith
