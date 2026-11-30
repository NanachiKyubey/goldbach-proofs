import Mathlib

open Finset

/- child 1 zh: 增量参数不超过十的负十四次方时，平方短区间 theta 方差满足带一次对数的上界。
   child 1 en: For increments at most ten to the minus fourteen, the squared short-interval theta variance obeys the single-log bound.
   child 2 zh: 增量参数在十的负十四次方与负十三次方之间时满足同一边界。
   child 2 en: For increments between ten to the minus fourteen and ten to the minus thirteen the same bound holds.
   Source: the increment bisection follows the split used by the Selberg short-interval theta variance route in goldbach-proofs (Cut2c2e590377dc3e31bcdd4497 and the related Selberg theta tasks). -/

theorem Conjectures.Cuts.Cut5f0b874f38cbe1abcc3f1ab3
    (hA : RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (14 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x8 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x8) - Chebyshev.theta x8 - x3 * x8) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ))
    (hB : RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → ¬ x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (14 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x8 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x8) - Chebyshev.theta x8 - x3 * x8) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)) :
    (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x8 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x8) - Chebyshev.theta x8 - x3 * x8) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)) := by
  intro hRH
  intro x2 x3 hx2 hx3 hx3b hx3c
  by_cases hle : x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (14 : ℕ)
  · exact hA hRH x2 x3 hx2 hx3 hle hx3c
  · exact hB hRH x2 x3 hx2 hx3 hx3b (fun h => hle h) hx3c
