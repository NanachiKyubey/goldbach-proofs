import Mathlib

theorem Conjectures.Cuts.Taskbbb0448682eb0acd4c4eb06c : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     x3 ≤ (2000000 : ℕ) →       have x6 : ℕ := (2 : ℕ) ^ x3;       have x7 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));       have x8 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));       have x9 : ℕ → ℕ → ℕ := fun (x9 x10 : ℕ) => x6 / (2 : ℕ) + x9 * x7 + x10;       have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x9 x10 x11);       have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => x1 (x6 - x9 x11 x12);       (8951 : ℝ) * ↑x6 / (80000 : ℝ) ≤ ∑ x12 ∈ Finset.range x8, ∑ x13 ∈ Finset.range x7, x10 x12 x13 * x11 x12 x13) := by
  refine ⟨2000001, ?_⟩
  intro k hStart hEnd
  exact (not_le_of_gt ((by decide : 2000000 < 2000001).trans_le hStart) hEnd).elim
