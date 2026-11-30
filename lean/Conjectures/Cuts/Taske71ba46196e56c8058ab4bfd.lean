import Mathlib

theorem Conjectures.Cuts.Taske71ba46196e56c8058ab4bfd : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) x1; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) =>   ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 x2),     ∑ x5 ∈ Finset.Icc (1 : ℕ) (x1 x2),       ∑ x6 ∈ Finset.Icc (1 : ℕ) (x1 x2),         have x7 : ℕ := x3 - ((2 : ℕ) ^ x4 + (2 : ℕ) ^ x5 + (2 : ℕ) ^ x6);         if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ); ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → x4 ≤ (1000000 : ℕ) → Even x4 → ∑ x8 ∈ Finset.range (x4 + (1 : ℕ)) with Odd x8, (x2 x4 x8 - (2 : ℝ) * ↑(x1 x4) ^ (3 : ℕ)) ^ (2 : ℕ) ≤ ((1 : ℝ) - (1 / 2 : ℝ)) * (2 : ℝ) * ↑x4 * ↑(x1 x4) ^ (6 : ℕ) := by
  refine ⟨(1000000 : ℕ) + 1, fun x4 h1 h2 _ => absurd h2 (by omega)⟩
