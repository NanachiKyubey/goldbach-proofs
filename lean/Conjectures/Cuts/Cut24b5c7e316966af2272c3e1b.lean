import Mathlib

/- L-goldbach-cut-f8cbe73a92e051eca60afd81, module Conjectures.Cuts.Cut24b5c7e316966af2272c3e1b.
   parent zh: 中段（10¹² < x ≤ exp 100）上 Mertens 素数倒数和的单侧下界。
   parent en: One-sided lower bound for the Mertens prime-reciprocal sum on the middle range 10¹² < x ≤ exp 100.
   h₁ zh: 解析核心：同样的 Mertens 下界，但以天花板取整的自变量表述——对 10¹² < x ≤ e¹⁰⁰，log log ⌈x⌉₊ + (欧拉常数 + 全素数级数项) − 2964e-9/log x ≤ ⌈x⌉₊ 以下素数倒数和。
   h₁ en: Analytic core: the same Mertens lower bound phrased at the ceiling argument — for 10^12 < x <= exp 100, log log ceil(x) + (Euler-Mascheroni + the all-primes series term) - 2964e-9/log x <= the prime-reciprocal sum below ceil(x).
   h₂ zh: 记账：对 x > 1，log log x ≤ log log ⌈x⌉₊（ceil 不减小对数对数）。
   h₂ en: Bookkeeping: for x > 1, log log x <= log log ceil(x) (ceiling does not decrease the log log).
   目标中 log log x ≤ log log ⌈x⌉₊（child 2，x > 10¹² 即可用），而 child 1 在 ⌈x⌉₊ 处给出同一上界，
   两式线性组合（linarith）即得目标。ceil 与 x 的差异被 child 2 的单调性吸收，解析内容集中在 child 1。
-/
theorem Conjectures.Cuts.Cut24b5c7e316966af2272c3e1b
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → Real.log (Real.log (↑⌈x1⌉₊ : ℝ)) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ))
    (h₂ : ∀ (x1 : ℝ), (1 : ℝ) < x1 → Real.log (Real.log x1) ≤ Real.log (Real.log (↑⌈x1⌉₊ : ℝ)))
    :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  intro x1 hx1low hx1high
  have hmono := h₂ x1 (by linarith)
  have hcore := h₁ x1 hx1low hx1high
  linarith
