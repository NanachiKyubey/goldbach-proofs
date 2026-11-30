import Mathlib

-- Splitting the two-sided Chebyshev certificate on the high segment 10^8 .. 10^10 into the
-- two admissible halves 10^8 .. 10^9 and 10^9 .. 10^10. Each half is an independent closed
-- sub-claim on a shorter segment, and the parent bound is recovered by one case split at 10^9.
-- Source: the frozen statement of L-goldbach-cut-8e78ac21647ba04105f97cb2 (Chebyshev psi error),
-- following the same range-halving pattern as the merged Conjectures.Cuts.Cut2e58509b50a150764c644e8b.
-- child 1 zh: 高段下半区间 10^8 至 10^9 上的双侧 Chebyshev 误差界。
-- child 1 en: Two-sided Chebyshev bound on the lower half 10^8 to 10^9 of the high segment.
-- child 2 zh: 高段上半区间 10^9 至 10^10 上的双侧 Chebyshev 误差界。
-- child 2 en: Two-sided Chebyshev bound on the upper half 10^9 to 10^10 of the high segment.

theorem Conjectures.Cuts.Cut0f6bd886cc5ebef1c373a3e0
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx₁ hx₂
  by_cases h : x ≤ (10 : ℝ) ^ (9 : ℕ)
  · exact h₁ x hx₁ h
  · exact h₂ x (le_of_lt (not_le.mp h)) hx₂
