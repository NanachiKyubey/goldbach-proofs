import Mathlib

theorem Conjectures.Cuts.Task27ab5b2b9d49a428d2d4d938 : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) x1; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) =>   ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 x2),     ∑ x5 ∈ Finset.Icc (1 : ℕ) (x1 x2),       ∑ x6 ∈ Finset.Icc (1 : ℕ) (x1 x2),         have x7 : ℕ := x3 - ((2 : ℕ) ^ x4 + (2 : ℕ) ^ x5 + (2 : ℕ) ^ x6);         if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, x5 ≤ (1000000 : ℕ) → Even x5 → ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)) with Odd x9, x2 x5 x9 ^ (2 : ℕ) ≤ ((2 : ℝ) - x3) * (2 : ℝ) * ↑x5 * ↑(x1 x5) ^ (6 : ℕ) := by
  refine ⟨(1 / 2 : ℝ), by norm_num, by norm_num, (1000000 : ℕ) + 1, ?_⟩
  intro x5 h1 h2 _
  omega
