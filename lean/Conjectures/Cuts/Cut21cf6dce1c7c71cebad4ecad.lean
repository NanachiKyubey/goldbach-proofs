import Mathlib

-- Cut for L-quadratic-primes-cut-4c6301f00e77d47e4d75cf89 (module Conjectures.Cuts.Cut21cf6dce1c7c71cebad4ecad).
-- child 1 zh: 起点 x1 小于 1000 的一侧，且要求见证 x2 不超过 1000：这一侧是有限段。
-- child 1 en: The side where the starting point x1 is below 1000, with the witness x2 required to
--            stay at or below 1000; this is the finite range.
-- child 2 zh: 起点 x1 已经不小于 1000 的一侧，见证必须越过 1000：无界的渐近内容都在这一支。
-- child 2 en: The side where x1 is already at least 1000 and the witness must pass 1000; all the
--            unbounded asymptotic content sits here.
-- The parent splits on x1 and uses the matching branch.

theorem Conjectures.Cuts.Cut21cf6dce1c7c71cebad4ecad
    (h₁ : ∀ (x1 : ℕ), x1 < (1000 : ℕ) → ∃ (x2 : ℕ), x1 < x2 ∧ x2 ≤ (1000 : ℕ) ∧ ∑ x3 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x4 ∈ (x3 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x4 ∧ x4 ^ (100000 : ℕ) ≤ x3 ^ (132301 : ℕ) ∧ x3 ^ (23 : ℕ) < x4 ^ (20 : ℕ), ↑((x3 ^ (2 : ℕ) + (1 : ℕ)).factorization x4) * Real.log ↑x4 ≤ (53 / 100 : ℝ) * ↑x2 * Real.log ↑x2)
    (h₂ : ∀ (x1 : ℕ), (1000 : ℕ) ≤ x1 → ∃ (x2 : ℕ), x1 < x2 ∧ (1000 : ℕ) < x2 ∧ ∑ x3 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x4 ∈ (x3 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x4 ∧ x4 ^ (100000 : ℕ) ≤ x3 ^ (132301 : ℕ) ∧ x3 ^ (23 : ℕ) < x4 ^ (20 : ℕ), ↑((x3 ^ (2 : ℕ) + (1 : ℕ)).factorization x4) * Real.log ↑x4 ≤ (53 / 100 : ℝ) * ↑x2 * Real.log ↑x2) :
    ∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ ∑ x3 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x4 ∈ (x3 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x4 ∧ x4 ^ (100000 : ℕ) ≤ x3 ^ (132301 : ℕ) ∧ x3 ^ (23 : ℕ) < x4 ^ (20 : ℕ), ↑((x3 ^ (2 : ℕ) + (1 : ℕ)).factorization x4) * Real.log ↑x4 ≤ (53 / 100 : ℝ) * ↑x2 * Real.log ↑x2 := by
  intro x1
  by_cases h : x1 < (1000 : ℕ)
  · obtain ⟨y, hy, -, hI⟩ := h₁ x1 h
    exact ⟨y, hy, hI⟩
  · obtain ⟨y, hy, -, hI⟩ := h₂ x1 (not_lt.mp h)
    exact ⟨y, hy, hI⟩
