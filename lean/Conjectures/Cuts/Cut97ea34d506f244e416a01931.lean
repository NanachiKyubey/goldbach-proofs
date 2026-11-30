import Mathlib

-- Cut for L-quadratic-primes-cut-15b89bc7f7148b012f092509 (module Conjectures.Cuts.Cut97ea34d506f244e416a01931).
-- child 1 zh: 起点 x2 不超过 1000 的一侧。任意正的常数参数下都能找到更靠后的见证；
--            这是有限段。
-- child 1 en: The side where the starting point x2 is at most 1000. For every positive constant
--            parameter a later witness exists; this is the finite range.
-- child 2 zh: 起点已经超过 1000 的一侧，同一常数参数下同样找得到见证；渐近内容在这一支。
-- child 2 en: The side where x2 already exceeds 1000, again solvable for the same constant
--            parameter; the asymptotic content sits here.
-- The parent fixes the constant to 1 and splits on the starting point.

theorem Conjectures.Cuts.Cut97ea34d506f244e416a01931
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x2 : ℕ), x2 ≤ (1000 : ℕ) → ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ((↑(Finset.filter Nat.Prime (Finset.Ioc x3 ((2 : ℕ) * x3))).card : ℝ) * (↑{x4 ∈ Finset.range ((2 : ℕ) * x3) | x4 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3}.card : ℝ)) ≤ ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) with Nat.Prime x4, ∑ x5 ∈ Finset.range ((2 : ℕ) * x3) with x5 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3, if x5 ^ (2 : ℕ) + (1 : ℕ) = x4 then (↑x4 : ℝ) else (0 : ℝ))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x2 : ℕ), (1000 : ℕ) < x2 → ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ((↑(Finset.filter Nat.Prime (Finset.Ioc x3 ((2 : ℕ) * x3))).card : ℝ) * (↑{x4 ∈ Finset.range ((2 : ℕ) * x3) | x4 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3}.card : ℝ)) ≤ ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) with Nat.Prime x4, ∑ x5 ∈ Finset.range ((2 : ℕ) * x3) with x5 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3, if x5 ^ (2 : ℕ) + (1 : ℕ) = x4 then (↑x4 : ℝ) else (0 : ℝ)) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ((↑(Finset.filter Nat.Prime (Finset.Ioc x3 ((2 : ℕ) * x3))).card : ℝ) * (↑{x4 ∈ Finset.range ((2 : ℕ) * x3) | x4 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3}.card : ℝ)) ≤ ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) with Nat.Prime x4, ∑ x5 ∈ Finset.range ((2 : ℕ) * x3) with x5 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3, if x5 ^ (2 : ℕ) + (1 : ℕ) = x4 then (↑x4 : ℝ) else (0 : ℝ) := by
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro x2
  by_cases h : x2 ≤ (1000 : ℕ)
  · exact h₁ (1 : ℝ) (by norm_num) x2 h
  · exact h₂ (1 : ℝ) (by norm_num) x2 (not_le.mp h)
