import Mathlib

-- Cut for L-quadratic-primes-cut-6b8fda421d0f97acd9a4a33f (module Conjectures.Cuts.Cutb0382ac6ca7ae87a6b60a910).
-- child 1 zh: 小界段。任意正的常数参数下，所有起点 x6 ≤ 10^6 都能找到更靠后的 n 满足不等式。
--            这一段是有限段的显式处理。
-- child 1 en: The small-bound half. For every positive constant parameter, every start x6 <= 10^6
--            admits a later n satisfying the inequality; this is the explicit finite range.
-- child 2 zh: 大界段。同样的常数参数下，所有更大的起点 x6 也能找到更靠后的 n；
--            解析内容全在这一支。
-- child 2 en: The large-bound half. For the same constant parameter, every larger start x6 also
--            admits a later n; all of the asymptotic content sits in this branch.
-- The parent fixes the constant to 1 and merges the two range halves with a case split.

theorem Conjectures.Cuts.Cutb0382ac6ca7ae87a6b60a910
    (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc x1 ((2 : ℕ) * x1)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range ((2 : ℕ) * x2) | x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x2}; have x3 : ℕ → ℝ := fun (x3 : ℕ) => ↑(x1 x3).card * ↑(x2 x3).card; have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ x1 x4, ∑ x6 ∈ x2 x4, ∑ x7 ∈ (Finset.range x5).erase (0 : ℕ), Real.cos ((2 : ℝ) * Real.pi * ↑x7 * ↑(x6 ^ (2 : ℕ) + (1 : ℕ)) / ↑x5); ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x6 : ℕ), x6 ≤ (1000000 : ℕ) → ∃ (x7 : ℕ), x6 < x7 ∧ -((1 : ℝ) - x5) * x3 x7 ≤ x4 x7)
    (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc x1 ((2 : ℕ) * x1)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range ((2 : ℕ) * x2) | x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x2}; have x3 : ℕ → ℝ := fun (x3 : ℕ) => ↑(x1 x3).card * ↑(x2 x3).card; have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ x1 x4, ∑ x6 ∈ x2 x4, ∑ x7 ∈ (Finset.range x5).erase (0 : ℕ), Real.cos ((2 : ℝ) * Real.pi * ↑x7 * ↑(x6 ^ (2 : ℕ) + (1 : ℕ)) / ↑x5); ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x6 : ℕ), (1000000 : ℕ) < x6 → ∃ (x7 : ℕ), x6 < x7 ∧ -((1 : ℝ) - x5) * x3 x7 ≤ x4 x7) :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc x1 ((2 : ℕ) * x1)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range ((2 : ℕ) * x2) | x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x2}; have x3 : ℕ → ℝ := fun (x3 : ℕ) => ↑(x1 x3).card * ↑(x2 x3).card; have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ x1 x4, ∑ x6 ∈ x2 x4, ∑ x7 ∈ (Finset.range x5).erase (0 : ℕ), Real.cos ((2 : ℝ) * Real.pi * ↑x7 * ↑(x6 ^ (2 : ℕ) + (1 : ℕ)) / ↑x5); ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ -((1 : ℝ) - x5) * x3 x7 ≤ x4 x7 := by
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro x6
  by_cases h : x6 ≤ (1000000 : ℕ)
  · exact h₁ (1 : ℝ) (by norm_num) x6 h
  · exact h₂ (1 : ℝ) (by norm_num) x6 (not_le.mp h)
