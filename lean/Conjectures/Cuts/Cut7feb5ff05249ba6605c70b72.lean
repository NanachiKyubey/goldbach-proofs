import Mathlib

-- child 1 zh: 数值段 10¹² < x ≤ 10¹⁹：在 Büthe 已核验 |ψ(x) − x| < 0.94√x 的范围内，用分部求和把这个误差界转成 Mertens 素数倒数和的上界。
-- child 1 en: Numerical range 10¹² < x ≤ 10¹⁹: inside the range where Büthe verified |ψ(x) − x| < 0.94√x, turn that error bound into the Mertens reciprocal-prime upper bound by summation by parts.
-- child 2 zh: 解析段 10¹⁹ < x ≤ e¹⁰⁰：改用基于零点的显式 ψ 误差界（x ≥ 10¹⁹ 时的 x/log x 级别估计）得到同一上界。
-- child 2 en: Analytic range 10¹⁹ < x ≤ e¹⁰⁰: get the same upper bound from a zero-based explicit psi error bound of size x/log x for x ≥ 10¹⁹.

theorem Conjectures.Cuts.Cut7feb5ff05249ba6605c70b72
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  intro x hx hx'
  by_cases h : x ≤ (10 : ℝ) ^ (19 : ℕ)
  · exact h₁ x hx h
  · exact h₂ x (lt_of_not_ge h) hx'
