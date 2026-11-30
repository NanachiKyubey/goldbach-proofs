import Mathlib

-- child 1 zh: 纯 Mathlib 的实数到上取整桥接（带右端点界与对数阈值证书）：对任意满足 e 的 100 次方小于 x、x 的自然对数落在 1500 与 3000 之间的实数，其上取整严格大于 e 的 100 次方且不超过 e 的 3000 次方的上取整，1500 不超过上取整的自然对数、1500 的自然对数又不超过上取整的对数-对数；同时对数-对数主项减去 2964e-9 除以对数单调不减，所以实数点上的值不超过其上取整点上的值。
-- child 1 en: Pure Mathlib continuous-to-ceiling bridge with a right-endpoint bound and logarithmic threshold certificates: for every real above e to the 100 whose log lies between 1500 and 3000, the ceiling is strictly above e to the 100 and at most the ceiling of e to the 3000, 1500 is at most the log of the ceiling and the log of 1500 is at most the log-log of the ceiling; moreover the log-log main term minus 2964e-9 over the log is monotone non-decreasing, so its value at the real point is at most its value at the ceiling point.
-- child 2 zh: 整数网格上（大于 e 的 100 次方且不超过 e 的 3000 次方的上取整）的素数倒数和离散下界：在右端点界与两条对数阈值证书成立的前提下，对数-对数主项加上梅塞尔-梅滕斯常数（欧拉-马歇罗尼常数加素数级数）再减去 2964e-9 除以对数，不超过小于该整数的全体素数的倒数之和。
-- child 2 en: Discrete integer-grid reciprocal-prime lower bound above e to the 100 and up to the ceiling of e to the 3000: given the right-endpoint bound and the two logarithmic threshold certificates, the log-log main term plus the Meissel-Mertens constant (Euler-Mascheroni constant plus the prime series) minus 2964e-9 over the log is at most the sum of the reciprocals of all primes below that integer.

theorem Conjectures.Cuts.Cut09c04c083f61caea57632c7b
    (h₁ : ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (1500 : ℝ) ≤ Real.log x2 → Real.log x2 ≤ (3000 : ℝ) → Real.exp (100 : ℝ) < (↑⌈x2⌉₊ : ℝ) ∧ ⌈x2⌉₊ ≤ ⌈Real.exp (3000 : ℝ)⌉₊ ∧ (1500 : ℝ) ≤ Real.log (↑⌈x2⌉₊ : ℝ) ∧ Real.log (1500 : ℝ) ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) ∧ Real.log (Real.log x2) - 2964e-9 / Real.log x2 ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x3 : ℕ), Real.exp (100 : ℝ) < (↑x3 : ℝ) → x3 ≤ ⌈Real.exp (3000 : ℝ)⌉₊ → (1500 : ℝ) ≤ Real.log (↑x3 : ℝ) → Real.log (1500 : ℝ) ≤ Real.log (Real.log (↑x3 : ℝ)) → Real.log (Real.log (↑x3 : ℝ)) + x1 - 2964e-9 / Real.log (↑x3 : ℝ) ≤ ∑ x6 ∈ Finset.range x3 with Nat.Prime x6, (1 : ℝ) / ↑x6))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (1500 : ℝ) ≤ Real.log x2 → Real.log x2 ≤ (3000 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6) := by
  have key : ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (1500 : ℝ) ≤ Real.log x2 →
      Real.log x2 ≤ (3000 : ℝ) →
      Real.log (Real.log x2) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1)) - 2964e-9 / Real.log x2 ≤
        ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 := by
    intro x2 hx hlo hhi
    obtain ⟨hceil, hbound, hcert1, hcert2, hmono⟩ := h₁ x2 hx hlo hhi
    have hgrid : Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1)) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ) ≤
        ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 :=
      h₂ ⌈x2⌉₊ hceil hbound hcert1 hcert2
    linarith
  exact key
