import Mathlib

-- child 1 zh: 梅塞尔–梅滕斯常数的上界 0.261498，外加从实数到上取整的单调桥：对数–对数主项减去 2964e-9 除以对数在区间 (exp 10, 10^8] 上单调不减，故实数点上的值不超过其上取整点上的值。
-- child 1 en: Meissel–Mertens upper enclosure 0.261498, together with the continuous-to-ceiling monotonicity bridge: the log-log main term minus 2964e-9 over the log is monotone non-decreasing on (exp 10, 10^8], so its value at a real point is at most its value at the ceiling point.
-- child 2 zh: 整数网格 [ceil(exp 10), 10^8] 上的素数倒数和离散下界：对数–对数主项加上 0.261498 再减去 2964e-9 除以对数，不超过小于该整数的全体素数的倒数之和。
-- child 2 en: Discrete integer-grid reciprocal-prime lower bound on [ceil(exp 10), 10^8]: the log-log main term plus 0.261498 minus 2964e-9 over the log is at most the sum of the reciprocals of all primes below that integer.
theorem Conjectures.Cuts.Cut91ccdadb8083834216d7f350
    (h₁ : Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) ≤ (0.261498 : ℝ) ∧
      ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) →
        Real.log (Real.log x2) - 2964e-9 / Real.log x2 ≤
          Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ))
    (h₂ : ∀ (x3 : ℕ), ⌈Real.exp (10 : ℝ)⌉₊ ≤ x3 → x3 ≤ (10 : ℕ) ^ (8 : ℕ) →
        Real.log (Real.log (↑x3 : ℝ)) + (0.261498 : ℝ) - 2964e-9 / Real.log (↑x3 : ℝ) ≤
          ∑ x5 ∈ Finset.range x3 with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)) := by
  dsimp only []
  intro x2 hx hx8
  have hM := h₁.1
  have hmono := h₁.2 x2 hx hx8
  have hlo : ⌈Real.exp (10 : ℝ)⌉₊ ≤ ⌈x2⌉₊ := Nat.ceil_le_ceil hx.le
  have hhi : ⌈x2⌉₊ ≤ (10 : ℕ) ^ (8 : ℕ) := by
    refine Nat.ceil_le.mpr ?_
    exact_mod_cast hx8
  have hgrid := h₂ ⌈x2⌉₊ hlo hhi
  linarith
