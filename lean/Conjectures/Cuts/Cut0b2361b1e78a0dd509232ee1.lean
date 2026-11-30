import Mathlib

-- 三路拆分：把 [10^14, sqrt 10 * 10^14] 按 x 的位置切成低、中、高三段，
-- 每段各给一条独立的单侧切比雪夫误差界，粘合时按 x 的落点分派。
-- child 1 zh: 低段：10^14 到 2 * 10^14 之间的单侧误差界
-- child 1 en: one sided error bound on the low segment from 10^14 up to 2 * 10^14
-- child 2 zh: 中段：2 * 10^14 到 25 * 10^13 之间的单侧误差界
-- child 2 en: one sided error bound on the middle segment from 2 * 10^14 up to 25 * 10^13
-- child 3 zh: 高段：25 * 10^13 到 sqrt 10 * 10^14 之间的单侧误差界
-- child 3 en: one sided error bound on the high segment from 25 * 10^13 up to sqrt 10 * 10^14

theorem Conjectures.Cuts.Cut0b2361b1e78a0dd509232ee1
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (2 : ℝ) * (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₃ : ∀ (x1 : ℝ), (25 : ℝ) * (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hlo h15 hsqrt h5
  by_cases hx : x ≤ (2 : ℝ) * (10 : ℝ) ^ (14 : ℕ)
  · exact h₁ x hlo hx
  · have hx' : (2 : ℝ) * (10 : ℝ) ^ (14 : ℕ) < x := not_le.mp hx
    by_cases hx2 : x ≤ (25 : ℝ) * (10 : ℝ) ^ (13 : ℕ)
    · exact h₂ x (le_of_lt hx') hx2
    · have hx2' : (25 : ℝ) * (10 : ℝ) ^ (13 : ℕ) < x := not_le.mp hx2
      exact h₃ x (le_of_lt hx2') hsqrt
