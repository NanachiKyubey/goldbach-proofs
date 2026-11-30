import Mathlib

-- child 1 zh: 纯 Mathlib 的实数到上取整桥接（带对数阈值证书）：对任意超过 10^19 的实数，其上取整严格大于 10^19，且 19 倍的 10 的自然对数小于上取整的自然对数、该阈值的自然对数又小于上取整的对数-对数；同时对数-对数主项减去 2964e-9 除以对数单调不减，所以实数点上的值不超过其上取整点上的值。
-- child 1 en: Pure Mathlib continuous-to-ceiling bridge with logarithmic threshold certificates: for every real above 10^19 the ceiling is strictly above 10^19, 19 times the natural log of 10 is below the log of the ceiling, and the log of that threshold is below the log-log of the ceiling; moreover the log-log main term minus 2964e-9 over the log is monotone non-decreasing, so its value at the real point is at most its value at the ceiling point.
-- child 2 zh: 整数网格上（大于 10^19）的素数倒数和离散下界：在两条对数阈值证书成立的前提下，对数-对数主项加上梅塞尔-梅滕斯常数（欧拉-马歇罗尼常数加素数级数）再减去 2964e-9 除以对数，不超过小于该整数的全体素数的倒数之和。
-- child 2 en: Discrete integer-grid reciprocal-prime lower bound above 10^19: given the two logarithmic threshold certificates, the log-log main term plus the Meissel-Mertens constant (Euler-Mascheroni constant plus the prime series) minus 2964e-9 over the log is at most the sum of the reciprocals of all primes below that integer.

theorem Conjectures.Cuts.Cut5d043121980c5d0d07e2aa35
    (h₁ : ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → (10 : ℕ) ^ (19 : ℕ) < ⌈x2⌉₊ ∧ (19 : ℝ) * Real.log (10 : ℝ) < Real.log (↑⌈x2⌉₊ : ℝ) ∧ Real.log ((19 : ℝ) * Real.log (10 : ℝ)) < Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) ∧ Real.log (Real.log x2) - 2964e-9 / Real.log x2 ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x3 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x3 → (19 : ℝ) * Real.log (10 : ℝ) < Real.log (↑x3 : ℝ) → Real.log ((19 : ℝ) * Real.log (10 : ℝ)) < Real.log (Real.log (↑x3 : ℝ)) → Real.log (Real.log (↑x3 : ℝ)) + x1 - 2964e-9 / Real.log (↑x3 : ℝ) ≤ ∑ x4 ∈ Finset.range x3 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  have key : ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 →
      Real.log (Real.log x2) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) - 2964e-9 / Real.log x2 ≤
        ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) := by
    intro x2 hx
    obtain ⟨hlo, hcert1, hcert2, hmono⟩ := h₁ x2 hx
    have hgrid : Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ) ≤
        ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) :=
      h₂ ⌈x2⌉₊ hlo hcert1 hcert2
    linarith
  exact key
