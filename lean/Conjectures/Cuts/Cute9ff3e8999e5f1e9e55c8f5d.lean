import Mathlib

-- Cut for L-quadratic-primes-cut-c411c3e808ffb8a90900ac1c (module Conjectures.Cuts.Cute9ff3e8999e5f1e9e55c8f5d).
-- child 1 zh: 截点以上但不超过 1000 的那一段，存在一个截点使整段都满足对数权重界；
--            这一支是有限段。
-- child 1 en: The stretch above the cutoff but no larger than 1000, with a cutoff that makes the
--            whole stretch satisfy the logarithmic weight bound; this branch is the finite range.
-- child 2 zh: 超过 1000 的无界尾部，同样存在一个截点覆盖整条尾部；渐近内容全在这一支。
-- child 2 en: The unbounded tail beyond 1000, again covered by a single cutoff; all asymptotic
--            content sits in this branch.
-- The parent merges the two cutoffs with max.

theorem Conjectures.Cuts.Cute9ff3e8999e5f1e9e55c8f5d
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → ∑ x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x5 ∧ x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ) ∧ x5 ^ (20 : ℕ) ≤ x4 ^ (23 : ℕ), Real.log ↑x5 ≤ (459 / 1000 : ℝ) * ↑x2 * Real.log ↑x2)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → ∑ x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x5 ∧ x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ) ∧ x5 ^ (20 : ℕ) ≤ x4 ^ (23 : ℕ), Real.log ↑x5 ≤ (459 / 1000 : ℝ) * ↑x2 * Real.log ↑x2) :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ∑ x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x5 ∧ x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ) ∧ x5 ^ (20 : ℕ) ≤ x4 ^ (23 : ℕ), Real.log ↑x5 ≤ (459 / 1000 : ℝ) * ↑x2 * Real.log ↑x2 := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨max a b, ?_⟩
  intro x2 hx2
  have ha' : a ≤ x2 := le_trans (le_max_left a b) hx2
  have hb' : b ≤ x2 := le_trans (le_max_right a b) hx2
  by_cases h : x2 ≤ (1000 : ℕ)
  · exact ha x2 ha' h
  · exact hb x2 hb' (not_le.mp h)
