import Mathlib

-- child 1 zh: 纯 Mathlib 的实数到左端点上取整桥接：对任意大于 10 的 19 次方的实数，其上取整大于 10 的 19 次方；又因函数 log(log t) 加 6836e-9 除以 log t 在 10 的 19 次方以上单调递增，故该函数在上取整减一处的值不超过在 x 处的值。
-- child 1 en: Pure Mathlib real-to-left-endpoint ceiling bridge: for every real above 10 to the 19, the ceiling exceeds 10 to the 19; and since log-log t plus 6836e-9 over log t is increasing above 10 to the 19, its value at the ceiling minus one is at most its value at x.
-- child 2 zh: 整数网格上（10 的 19 次方以上）的素数倒数和离散上界：取小区间左端点 x3 减一处的对数-对数主项加梅塞尔-梅滕斯常数（欧拉-马歇罗尼常数加素数级数）再加 6836e-9 除以对数，不小于小于 x3 的全体素数的倒数之和。
-- child 2 en: Discrete integer-grid reciprocal-prime upper bound above 10 to the 19: the log-log main term at the left endpoint x3 minus one, plus the Meissel-Mertens constant (Euler-Mascheroni constant plus the prime series), plus 6836e-9 over the log, is at least the sum of the reciprocals of all primes below x3.

theorem Conjectures.Cuts.Cut94995e278f9476542ebf5772
    (h₁ : ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → (10 : ℕ) ^ (19 : ℕ) < ⌈x2⌉₊ ∧ Real.log (Real.log (↑(⌈x2⌉₊ - (1 : ℕ)) : ℝ)) + 6836e-9 / Real.log (↑(⌈x2⌉₊ - (1 : ℕ)) : ℝ) ≤ Real.log (Real.log x2) + 6836e-9 / Real.log x2)
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x3 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x3 → ∑ x4 ∈ Finset.range x3 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log (↑(x3 - (1 : ℕ)) : ℝ)) + x1 + 6836e-9 / Real.log (↑(x3 - (1 : ℕ)) : ℝ)))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  have key : ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 →
      ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤
        Real.log (Real.log x2) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) + 6836e-9 / Real.log x2 := by
    intro x2 hx
    obtain ⟨hlo, hmono⟩ := h₁ x2 hx
    have hgrid : ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤
        Real.log (Real.log (↑(⌈x2⌉₊ - (1 : ℕ)) : ℝ)) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) +
          6836e-9 / Real.log (↑(⌈x2⌉₊ - (1 : ℕ)) : ℝ) :=
      h₂ ⌈x2⌉₊ hlo
    linarith
  exact key
