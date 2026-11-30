import Mathlib

-- child 1 zh: Axler（2018，INTEGERS 18，A52，命题 7）左半不等式（原文对一切 x > 1 成立）在 x > e^100 上的特例：p ≤ x 的素数倒数和不小于 log log x + B 减去 1/(20 log^3 x) + 3/(16 log^4 x)，B 为 Mertens 常数。
-- child 1 en: Axler (2018, INTEGERS 18, A52, Prop. 7), left inequality (stated there for every x > 1), specialised to x > e^100: the sum of 1/p over p <= x is at least log log x + B - (1/(20 log^3 x) + 3/(16 log^4 x)), with B the Mertens constant.
-- child 2 zh: 初等转换（现在即可证明）：log x ≥ 4500 时，把求和从 p ≤ x 改成 p < ⌈x⌉ 至多丢掉端点项 1/x ≤ 2e^(-4500)，而 Axler 误差 1/(20 log^3 x) + 3/(16 log^4 x) 远小于 2964e-9/log x，所以 p ≤ x 的和加上 Axler 误差不超过 p < ⌈x⌉ 的和加上 2964e-9/log x。
-- child 2 en: Elementary transfer, provable now: for log x >= 4500, passing from p <= x to p < ceil(x) loses at most the endpoint term 1/x <= 2 e^(-4500), and Axler's error 1/(20 log^3 x) + 3/(16 log^4 x) is far below 2964e-9/log x, so the sum over p <= x plus Axler's error is at most the sum over p < ceil(x) plus 2964e-9/log x.
-- Reason: child 1 is the published estimate, already an open citation node from the cut of the
-- range log x <= 3000; child 2 only moves the endpoint and compares the two error terms.

theorem Conjectures.Cuts.Cutf7a777ee10690cd653469186
    (h1 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log (Real.log x2) + x1 - ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) ≤ ∑ x5 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
    (h2 : ∀ (x1 : ℝ), (4500 : ℝ) ≤ Real.log x1 → ∑ x3 ∈ Finset.range (⌊x1⌋₊ + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) + ((1 : ℝ) / ((20 : ℝ) * Real.log x1 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x1 ^ (4 : ℕ))) ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) + 2964e-9 / Real.log x1) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (4500 : ℝ) ≤ Real.log x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5) := by
  dsimp only at h1 ⊢
  intro x hx hL
  have hA := h1 x hx
  have hT := h2 x hL
  linarith
