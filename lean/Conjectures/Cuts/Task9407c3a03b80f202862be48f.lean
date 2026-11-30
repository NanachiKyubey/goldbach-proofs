import Mathlib

theorem Conjectures.Cuts.Task9407c3a03b80f202862be48f :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → (10 : ℝ) ^ (12 : ℕ) ≤ ↑x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → ↑x8 ≤ (10 : ℝ) ^ (15 : ℕ) → ↑{x15 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x15 ∧ Even x15 ∧ ∀ x16 ∈ Finset.range (x15 + (1 : ℕ)), ¬(Nat.Prime x16 ∧ Nat.Prime (x15 - x16))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1) := by
  intro _x1 _hx1 _x3 _x4 _hx3 _hx4
  refine ⟨(10 : ℕ) ^ (15 : ℕ) + 1, ?_⟩
  intro x8 _x9 hx7 _h12 _h9 _hH hx15
  have hx15n : x8 ≤ (10 : ℕ) ^ (15 : ℕ) := by exact_mod_cast hx15
  omega
