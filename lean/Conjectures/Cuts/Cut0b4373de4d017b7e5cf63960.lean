import Mathlib

-- child 1 zh: 左半区间：在同一区间中点及以下的部分上，同一估计成立。
-- child 1 en: Left half: on the part of the same range up to its midpoint, the same bound holds.
-- child 2 zh: 右半区间：在同一区间中点以上的部分上，同一估计成立。
-- child 2 en: Right half: on the part of the same range above its midpoint, the same bound holds.

theorem Conjectures.Cuts.Cut0b4373de4d017b7e5cf63960
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (((10 : ℝ) ^ (17 : ℕ)) + ((10 : ℝ) ^ (19 : ℕ))) / 2 → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (((10 : ℝ) ^ (17 : ℕ)) + ((10 : ℝ) ^ (19 : ℕ))) / 2 < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  by_cases hmid : x1 ≤ (((10 : ℝ) ^ (17 : ℕ)) + ((10 : ℝ) ^ (19 : ℕ))) / 2
  · exact h₁ x1 hlo hmid
  · exact h₂ x1 (by linarith) hhi
