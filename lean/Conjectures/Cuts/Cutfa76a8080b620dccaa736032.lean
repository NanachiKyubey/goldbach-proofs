import Mathlib

/- L-goldbach-cut-2afe702aeaa546cee8e10585, module Conjectures.Cuts.Cutfa76a8080b620dccaa736032.
   child 1 zh: 区间 10^11 至 5 倍的 10^11 上，psi 与 x 之差不超过 0.94 倍平方根。
   child 1 en: On the interval from ten to the eleventh up to five times that, psi stays within 0.94 square roots of x.
   child 2 zh: 区间 5 倍的 10^11 至 10^12 上，psi 与 x 之差不超过 0.94 倍平方根。
   child 2 en: On the upper half of the decade, psi stays within 0.94 square roots of x.
   The parent covers the whole decade, so the two children bisect it at the midpoint. -/

theorem Conjectures.Cuts.Cutfa76a8080b620dccaa736032
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hlow hhigh
  by_cases hm : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ)
  · exact h₁ x1 hlow hm
  · exact h₂ x1 (not_le.mp hm) hhigh
