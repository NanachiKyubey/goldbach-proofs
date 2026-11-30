import Mathlib

theorem Conjectures.Cuts.Task98e38febeaf412c92eee3967 : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := (2 : ℕ) ^ x2;     have x5 : ℕ := x4 / (8 : ℕ);     have x6 : ℕ := (2 : ℕ) ^ (((7 : ℕ) * x2 + (11 : ℕ)) / (12 : ℕ));     have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);     have x8 : ℕ → ℝ := fun (x8 : ℕ) => ∑ x9 ∈ Finset.range x5, x7 ((4 : ℕ) * x5 + x9) * x7 ((4 : ℕ) * x5 - x9 + x8);     ∑ x9 ∈ Finset.range x6, x8 x9 - ↑x6 * x8 (0 : ℕ) ≤ (0 : ℝ) → ∑ x10 ∈ Finset.range x6, x8 x10 - ↑x6 * x8 (0 : ℕ) ≤ ↑x6 * ↑x4 / (64 : ℝ)) := by
  refine ⟨0, ?_⟩
  intro x2 hx2 x4 x5 x6 x7 x8 h
  have hR : (0 : ℝ) ≤ (↑x6 : ℝ) * (↑x4 : ℝ) / (64 : ℝ) := by positivity
  linarith
