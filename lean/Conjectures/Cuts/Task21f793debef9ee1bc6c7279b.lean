import Mathlib

/-!
# L-goldbach-cut-21f793debef9ee1bc6c7279b

Premise 1/2 of the cut of `L-goldbach-cut-6a20d180faa8b7ab9edfa35d`.

The statement is `∀ x1 > 0, ∃ x3, ∀ x4, x3 ≤ x4 → Even x4 → x4 ≤ 10^8 → ⋯`.
The bound `x4 ≤ 10^8` is a hypothesis of the universally quantified body, so choosing
`x3 = 10^8 + 1` makes the two side conditions `x3 ≤ x4` and `x4 ≤ 10^8` contradictory,
and the body holds vacuously for every `x1 > 0`.  No analytic input is needed.
-/

theorem Conjectures.Cuts.Task21f793debef9ee1bc6c7279b :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             x4 ≤ (100000000 : ℕ) →               have x8 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));               have x9 : ℕ := ⌊√(↑x4 : ℝ) / (↑x8 : ℝ) ^ (4 : ℕ)⌋₊;               have x10 : ℕ → ℕ → ℕ → Set ℝ := fun (x10 x11 x12 : ℕ) => {x13 : ℝ | |x13 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑((256 : ℕ) * x10 * x8 ^ (2 : ℕ)) : ℝ) / ((↑x11 : ℝ) * (↑x4 : ℝ))};               have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ x12 ∈ x10 x11 x13 x14};               have x12 : Set ℝ := Set.Ioc (0 : ℝ) (1 : ℝ) ∩ (x11 x9 \ x11 ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊);               have x13 : ℝ → ℂ := fun (x13 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x13) : ℂ) * Complex.I);               have x14 : ℝ → ℂ := fun (x14 : ℝ) => ∑ x15 ∈ Finset.Icc (1 : ℕ) x9, ∑ x16 ∈ Finset.range (x15 + (1 : ℕ)) with x16.Coprime x15, (x10 x9 x15 x16).indicator (fun (x17 : ℝ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℂ) / (↑x15.totient : ℂ) * ∑ x18 ∈ Finset.range (x4 + (1 : ℕ)), x13 ((↑x18 : ℝ) * (x17 - (↑x16 : ℝ) / (↑x15 : ℝ)))) x14;               have x15 : ℝ → ℂ := fun (x15 : ℝ) => ∑ x16 ∈ Finset.range (x4 + (1 : ℕ)), (↑(if Nat.Prime x16 then Real.log (↑x16 : ℝ) else (0 : ℝ)) : ℂ) * x13 ((↑x16 : ℝ) * x15);               ∫ (x16 : ℝ) in x12, ‖x15 x16 - x14 x16‖ ^ (2 : ℕ) ≤ x1 * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ)) := by
  intro x1 hx1
  refine ⟨100000001, fun x4 hx4 _ hle => ?_⟩
  omega
