import Mathlib

-- child 1 zh: 纯 Mathlib 的实数到左端点上取整桥接：对任意满足 10 的 12 次方小于 x、x 不超过 10 的 15 次方的实数，其上取整落在整数窗口内；又因函数 log(log t) 加 6836e-9 除以 log t 在 10 的 12 次方以上单调递增，故该函数在上取整减一处的值不超过在 x 处的值。
-- child 1 en: Pure Mathlib real-to-left-endpoint ceiling bridge: for every real above 10 to the 12 and at most 10 to the 15, the ceiling lies in the integer window; and since log-log t plus 6836e-9 over log t is increasing above 10 to the 12, its value at the ceiling minus one is at most its value at x.
-- child 2 zh: 整数网格上（10 的 12 次方到 10 的 15 次方）的素数倒数和离散上界：取小区间左端点 x3 减一处的对数-对数主项加梅塞尔-梅滕斯常数（欧拉-马歇罗尼常数加素数级数）再加 6836e-9 除以对数，不小于小于 x3 的全体素数的倒数之和。
-- child 2 en: Discrete integer-grid reciprocal-prime upper bound between 10 to the 12 and 10 to the 15: the log-log main term at the left endpoint x3 minus one, plus the Meissel-Mertens constant (Euler-Mascheroni constant plus the prime series), plus 6836e-9 over the log, is at least the sum of the reciprocals of all primes below x3.

theorem Conjectures.Cuts.Cut0f45b7975b8aa985cbdc24e5
    (h₁ : ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℕ) ^ (12 : ℕ) < ⌈x2⌉₊ ∧ ⌈x2⌉₊ ≤ (10 : ℕ) ^ (15 : ℕ) ∧ Real.log (Real.log (↑(⌈x2⌉₊ - (1 : ℕ)) : ℝ)) + 6836e-9 / Real.log (↑(⌈x2⌉₊ - (1 : ℕ)) : ℝ) ≤ Real.log (Real.log x2) + 6836e-9 / Real.log x2)
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x3 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (15 : ℕ) → ∑ x5 ∈ Finset.range x3 with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log (↑(x3 - (1 : ℕ)) : ℝ)) + x1 + 6836e-9 / Real.log (↑(x3 - (1 : ℕ)) : ℝ)))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  have key : ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) →
      ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤
        Real.log (Real.log x2) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) + 6836e-9 / Real.log x2 := by
    intro x2 hx hx15
    obtain ⟨hlo, hhi, hmono⟩ := h₁ x2 hx hx15
    have hgrid : ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤
        Real.log (Real.log (↑(⌈x2⌉₊ - (1 : ℕ)) : ℝ)) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) +
          6836e-9 / Real.log (↑(⌈x2⌉₊ - (1 : ℕ)) : ℝ) :=
      h₂ ⌈x2⌉₊ hlo hhi
    linarith
  exact key
