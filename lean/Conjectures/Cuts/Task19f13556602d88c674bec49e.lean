import Mathlib

theorem Conjectures.Cuts.Task19f13556602d88c674bec49e :
    (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 x6 : ℕ),         x4 ≤ x5 →           x5 ≤ (10 : ℕ) ^ (12 : ℕ) →             (0 : ℕ) < x6 →               x6 < x5 →                 have x11 : Finset ℕ := {x11 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x11 ∧ x11 + x6 ≤ x5 ∧ Nat.Prime (x11 + x6)};                 have x12 : ℝ := ∏ x12 ∈ x6.primeFactors with (2 : ℕ) < x12, ((↑x12 : ℝ) - (1 : ℝ)) / ((↑x12 : ℝ) - (2 : ℝ));                 (↑x11.card : ℝ) ≤ ((283 / 50 : ℝ) + x2) * x1 * (↑x5 : ℝ) * x12 / Real.log (↑x5 : ℝ) ^ (2 : ℕ)) := by
  dsimp only
  intro _x2 _hx2
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + (1 : ℕ), ?_⟩
  intro x5 _x6 hx4 hxle
  omega
