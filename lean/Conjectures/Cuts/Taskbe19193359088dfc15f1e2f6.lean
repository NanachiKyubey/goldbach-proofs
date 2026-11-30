import Mathlib

theorem Conjectures.Cuts.Taskbe19193359088dfc15f1e2f6 :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ → ℝ → ℂ := fun (x4 x5 : ℕ) (x6 : ℝ) => x3 x4 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x5 : ℕ → ℕ → Set ℝ := fun (x5 x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x5 ⌊√(↑x7 : ℝ) / (↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊ x7; have x8 : Set ℝ → ℕ → ℕ → ℂ := fun (x8 : Set ℝ) (x9 x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x8.indicator (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, x12 ≤ (1000000 : ℕ) → Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (x8 (x7 x12 ∪ x6 x12)ᶜ x12 x12).re := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 _
  refine ⟨1000001, ?_⟩
  intro x12 h1 h2 _
  omega
