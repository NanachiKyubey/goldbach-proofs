import Mathlib

-- child 1 zh: 指数参数 0 < x1 ≤ 1 上的对数节省计数界。
-- child 1 en: The log-saving counting bound on the exponent range 0 < x1 <= 1.
-- child 2 zh: 指数参数 x1 > 1 上的同一计数界。
-- child 2 en: The same counting bound on the exponent range x1 > 1.

theorem Conjectures.Cuts.Cut2ad3372259c571890d0f7489
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → x8 ^ (2 : ℕ) ≤ x7 → (2 : ℕ) * x8 ≤ x7 → ↑x7 ^ (7 / 120 : ℝ) * Real.log ↑x7 ^ x4 ≤ ↑x8 → ↑{x14 ∈ Finset.Icc (x7 - x8) x7 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x5 * ↑x8 / Real.log ↑x7 ^ x1)
    (h2 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → x8 ^ (2 : ℕ) ≤ x7 → (2 : ℕ) * x8 ≤ x7 → ↑x7 ^ (7 / 120 : ℝ) * Real.log ↑x7 ^ x4 ≤ ↑x8 → ↑{x14 ∈ Finset.Icc (x7 - x8) x7 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x5 * ↑x8 / Real.log ↑x7 ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → x8 ^ (2 : ℕ) ≤ x7 → (2 : ℕ) * x8 ≤ x7 → ↑x7 ^ (7 / 120 : ℝ) * Real.log ↑x7 ^ x4 ≤ ↑x8 → ↑{x14 ∈ Finset.Icc (x7 - x8) x7 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x5 * ↑x8 / Real.log ↑x7 ^ x1) := by
  intro x1 h0 h0'
  by_cases hcut : x1 ≤ (1 : ℝ)
  · exact h1 x1 h0 h0' hcut
  · exact h2 x1 h0 h0' (lt_of_not_ge hcut)
