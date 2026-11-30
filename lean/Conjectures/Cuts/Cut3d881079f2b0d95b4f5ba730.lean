import Mathlib

-- child 1 zh: 数值段 10¹² < k ≤ 10¹⁹：在 Büthe 已核验 |ψ(x) − x| < 0.94√x 的范围内，用分部求和把这个误差界转成 Mertens 素数倒数和的下界。
-- child 1 en: Numerical range 10¹² < k ≤ 10¹⁹: inside the range where Büthe verified |ψ(x) − x| < 0.94√x, turn that error bound into the Mertens reciprocal-prime lower bound by summation by parts.
-- child 2 zh: 解析段 k > 10¹⁹：改用基于零点的显式 ψ 误差界（x ≥ 10¹⁹ 时的 x/log x 级别估计）得到同一下界。
-- child 2 en: Analytic range k > 10¹⁹: get the same lower bound from a zero-based explicit psi error bound of size x/log x for x ≥ 10¹⁹.

theorem Conjectures.Cuts.Cut3d881079f2b0d95b4f5ba730
    (h₁ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (19 : ℕ) → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ))
    (h₂ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x2 → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  dsimp only at h₁ h₂ ⊢
  intro k hk
  by_cases h : k ≤ (10 : ℕ) ^ (19 : ℕ)
  · exact h₁ k hk h
  · exact h₂ k (lt_of_not_ge h)
