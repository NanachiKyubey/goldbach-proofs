import Mathlib

/- L-goldbach-cut-8953c8c1f6b4925fa6164614, module Conjectures.Cuts.Cutd99b5ce72a08a43ced60a594.
   child 1 zh: 区间 10^10 至 2.5 倍的 10^10 上，psi 与 x 之差不超过 0.94 倍平方根。
   child 1 en: On the first quarter of the decade psi stays within 0.94 square roots of x.
   child 2 zh: 区间 2.5 至 5 倍的 10^10 上，psi 与 x 之差不超过 0.94 倍平方根。
   child 2 en: On the second quarter of the decade psi stays within 0.94 square roots of x.
   child 3 zh: 区间 5 至 7.5 倍的 10^10 上，psi 与 x 之差不超过 0.94 倍平方根。
   child 3 en: On the third quarter of the decade psi stays within 0.94 square roots of x.
   child 4 zh: 区间 7.5 倍的 10^10 至 10^11 上，psi 与 x 之差不超过 0.94 倍平方根。
   child 4 en: On the last quarter of the decade psi stays within 0.94 square roots of x.
   The parent covers the whole decade, so the four children cut it at its three quarter points. -/

theorem Conjectures.Cuts.Cutd99b5ce72a08a43ced60a594
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₃ : ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ) < x1 → x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₄ : ∀ (x1 : ℝ), (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hlow hhigh
  by_cases hq1 : x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact h₁ x1 hlow hq1
  · by_cases hq2 : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)
    · exact h₂ x1 (not_le.mp hq1) hq2
    · by_cases hq3 : x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
      · exact h₃ x1 (not_le.mp hq2) hq3
      · exact h₄ x1 (not_le.mp hq3) hhigh
