import Mathlib

-- child 1 zh: 纯 Mathlib 的实数到上取整桥接：在区间 (exp 10, 10^12] 上，对数-对数主项减去 2964e-9 除以对数单调不减，所以实数点上的值不超过其上取整点上的值；同时上取整本身仍落在窗口 (exp 10, 10^12] 之内，即 exp 10 小于该上取整且该上取整不超过 10^12。
-- child 1 en: Pure Mathlib continuous-to-ceiling bridge: on the window (exp 10, 10^12] the log-log main term minus 2964e-9 over the log is monotone non-decreasing, so its value at a real point is at most its value at the ceiling point; the ceiling itself stays inside the window, i.e. exp 10 is below it and it is at most 10^12.
-- child 2 zh: 整数网格 (exp 10, 10^12] 上的素数倒数和离散下界：对数-对数主项加上梅塞尔-梅滕斯常数（欧拉-马歇罗尼常数加素数级数）再减去 2964e-9 除以对数，不超过小于该整数的全体素数的倒数之和。
-- child 2 en: Discrete integer-grid reciprocal-prime lower bound on (exp 10, 10^12]: the log-log main term plus the Meissel-Mertens constant (Euler-Mascheroni constant plus the prime series) minus 2964e-9 over the log is at most the sum of the reciprocals of all primes below that integer.

theorem Conjectures.Cuts.Cut5e3d951d76d3b488698d469b
    (h₁ : ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.exp (10 : ℝ) < (↑⌈x2⌉₊ : ℝ) ∧ ⌈x2⌉₊ ≤ (10 : ℕ) ^ (12 : ℕ) ∧ Real.log (Real.log x2) - 2964e-9 / Real.log x2 ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x3 : ℕ), Real.exp (10 : ℝ) < (↑x3 : ℝ) → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → Real.log (Real.log (↑x3 : ℝ)) + x1 - 2964e-9 / Real.log (↑x3 : ℝ) ≤ ∑ x5 ∈ Finset.range x3 with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)) := by
  have key : ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) →
      Real.log (Real.log x2) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) - 2964e-9 / Real.log x2 ≤
        ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) := by
    intro x2 hx hx12
    obtain ⟨hlo, hhi, hmono⟩ := h₁ x2 hx hx12
    have hgrid : Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ) ≤
        ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) :=
      h₂ ⌈x2⌉₊ hlo hhi
    linarith
  exact key
