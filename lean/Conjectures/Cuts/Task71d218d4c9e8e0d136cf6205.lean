import Mathlib

theorem Conjectures.Cuts.Task71d218d4c9e8e0d136cf6205 :
    ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     x2 ≤ (1000 : ℕ) →       have x5 : ℕ := (2 : ℕ) ^ x2;       have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};       have x7 : Finset ℕ := {x7 ∈ x6 | IsPrimePow x7 ∧ IsPrimePow (x5 - x7)};       (1 / 10 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ) + ↑((2 : ℕ) * ((x5.sqrt + (1 : ℕ)) * (Nat.log (2 : ℕ) x5 + (1 : ℕ)))) ≤ ↑x7.card := by
  refine ⟨1001, ?_⟩
  intro x2 hx2 hx3
  exact absurd hx3 (by omega)
