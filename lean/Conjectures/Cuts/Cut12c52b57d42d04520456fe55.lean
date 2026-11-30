import Mathlib

-- child 1 zh: 区间 [3·10^9, 4·10^9] 上 psi 的显式误差界成立。
-- child 1 en: On the interval from three to four times ten to the ninth the explicit psi bound holds.
-- child 2 zh: 区间 (4·10^9, 6·10^9] 上同一边界成立。
-- child 2 en: On the interval from four to six times ten to the ninth the same bound holds.

theorem Conjectures.Cuts.Cut12c52b57d42d04520456fe55
    (h0 : ∀ (x1 : ℝ), (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (6 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → (x1 ≤ (4 : ℝ) * (10 : ℝ) ^ (9 : ℕ)) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (6 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → ((4 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (6 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h3 h6
  by_cases h : x1 ≤ (4 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact h0 x1 h3 h6 h
  · exact h2 x1 h3 h6 (lt_of_not_ge h)
