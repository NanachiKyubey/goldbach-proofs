import Mathlib

-- child 1 zh: 左半区间：在同一区间中点及以下的部分上，同一估计成立。
-- child 1 en: Left half: on the part of the same range up to its midpoint, the same bound holds.
-- child 2 zh: 右半区间：在同一区间中点以上的部分上，同一估计成立。
-- child 2 en: Right half: on the part of the same range above its midpoint, the same bound holds.

theorem Conjectures.Cuts.Cutcf898ff546b1c00d5db6832d
    (h₁ : ∀ (x1 : ℝ), (90000000000 : ℝ) ≤ x1 → x1 ≤ (((90000000000 : ℝ)) + ((640000000000 : ℝ))) / 2 → Chebyshev.psi x1 - x1 ≤ 0.88 * √x1)
    (h₂ : ∀ (x1 : ℝ), (((90000000000 : ℝ)) + ((640000000000 : ℝ))) / 2 < x1 → x1 ≤ (640000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.88 * √x1)
    : (∀ (x1 : ℝ), (90000000000 : ℝ) ≤ x1 → x1 ≤ (640000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.88 * √x1) := by
  intro x1 hlo hhi
  by_cases hmid : x1 ≤ (((90000000000 : ℝ)) + ((640000000000 : ℝ))) / 2
  · exact h₁ x1 hlo hmid
  · exact h₂ x1 (by linarith) hhi
