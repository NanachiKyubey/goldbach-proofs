import Mathlib

-- child 1 zh: Axler（2018，INTEGERS 18，论文 A52，命题 7）右半不等式（原文对 x ≥ 46909074 成立）在 x > 10^15 上的特例：p ≤ x 的素数倒数和至多 log log x + B + 1/(20 log^3 x) + 3/(16 log^4 x)，B 为 Mertens 常数。
-- child 1 en: Axler (2018, INTEGERS 18, paper A52, Prop. 7), right inequality (stated for x >= 46909074), specialised to x > 10^15: the sum of 1/p over p <= x is at most log log x + B + 1/(20 log^3 x) + 3/(16 log^4 x), with B the Mertens constant.
-- child 2 zh: 初等转换（现在即可证明）：x > e^100 时，把求和从 p ≤ x 换成 p < ⌈x⌉ 只会变小，而 log x > 100 时 Axler 误差 1/(20 log^3 x) + 3/(16 log^4 x) 小于 6836e-9/log x，所以 p < ⌈x⌉ 的和加 Axler 误差不超过 p ≤ x 的和加 6836e-9/log x。
-- child 2 en: Elementary transfer, provable now: for x > e^100, passing from p <= x to p < ceil(x) can only drop terms, and for log x > 100 Axler's error 1/(20 log^3 x) + 3/(16 log^4 x) is below 6836e-9/log x, so the sum over p < ceil(x) plus Axler's error is at most the sum over p <= x plus 6836e-9/log x.

theorem Conjectures.Cuts.Cutcdf6f961964e4ed7e73714cc
    (h1 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)))))
    (h2 : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) + ((1 : ℝ) / ((20 : ℝ) * Real.log x1 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x1 ^ (4 : ℕ))) ≤ ∑ x3 ∈ Finset.range (⌊x1⌋₊ + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) + 6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.exp (100 : ℝ) < x1 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) := by
  dsimp only at h1
  intro x _ hx
  have he : (10 : ℝ) ^ (15 : ℕ) < Real.exp (100 : ℝ) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hpow : Real.exp (100 : ℝ) = Real.exp 1 ^ (100 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    calc (10 : ℝ) ^ (15 : ℕ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 100
  have hA := h1 x (lt_trans he hx)
  have hT := h2 x hx
  linarith
