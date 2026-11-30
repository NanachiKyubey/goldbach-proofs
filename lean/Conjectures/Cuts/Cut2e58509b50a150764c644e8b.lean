import Mathlib

-- Splitting the one-sided Chebyshev certificate psi x - x <= 0.94 sqrt x on the frozen
-- range 10^14 .. 10^19 into its two independent halves 10^14 .. 10^16 and 10^16 .. 10^19.
-- Each half is a self-contained closed sub-claim on a shorter range, and the parent bound
-- is recovered by a plain case split at 10^16.
-- child 1 zh: 下段区间 10^14 至 10^16 上的单侧 Chebyshev 误差界 psi x - x <= 0.94 sqrt x。
-- child 1 en: One-sided Chebyshev bound psi x - x <= 0.94 sqrt x on the lower range 10^14 to 10^16.
-- child 2 zh: 上段区间 10^16 至 10^19 上的单侧 Chebyshev 误差界 psi x - x <= 0.94 sqrt x。
-- child 2 en: One-sided Chebyshev bound psi x - x <= 0.94 sqrt x on the upper range 10^16 to 10^19.

theorem Conjectures.Cuts.Cut2e58509b50a150764c644e8b
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (16 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hx₁ hx₂
  by_cases h : x ≤ (10 : ℝ) ^ (16 : ℕ)
  · exact h₁ x hx₁ h
  · exact h₂ x (le_of_lt (not_le.mp h)) hx₂
