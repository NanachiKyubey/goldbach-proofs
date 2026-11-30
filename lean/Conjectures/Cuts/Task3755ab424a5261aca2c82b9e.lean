import Mathlib

-- L-goldbach-cut-3755ab424a5261aca2c82b9e
-- Early range: the window exception count satisfies the frozen bound.
-- The origin x7 is existentially quantified before the range condition
-- x8 <= 10^12 on the window start, so the origin can be taken above the
-- finite cut-off; then no admissible x8 exists and the body is vacuous.

theorem Conjectures.Cuts.Task3755ab424a5261aca2c82b9e :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → ↑x8 ≤ (10 : ℝ) ^ (12 : ℕ) → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → ↑{x14 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1 := by
  intro x1 _ x3 x4 _ _
  refine ⟨10 ^ (12 : ℕ) + 1, ?_⟩
  intro x8 x9 hx7 hx8 _ _
  have hcut : (10 : ℝ) ^ (12 : ℕ) = ((10 ^ (12 : ℕ) : ℕ) : ℝ) := by norm_num
  have hx8' : x8 ≤ 10 ^ (12 : ℕ) := by
    have h : (x8 : ℝ) ≤ ((10 ^ (12 : ℕ) : ℕ) : ℝ) := by rw [← hcut]; exact hx8
    exact_mod_cast h
  omega
