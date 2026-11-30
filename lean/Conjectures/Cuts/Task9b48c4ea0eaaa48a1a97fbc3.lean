import Mathlib

theorem Conjectures.Cuts.Task9b48c4ea0eaaa48a1a97fbc3 : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → x4 ≤ (10 : ℕ) ^ (19 : ℕ) → x4 ≤ (10 : ℕ) ^ (18 : ℕ) → -(9 / 5 : ℝ) * ↑x4 ≤ (∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x10 ^ (2 : ℕ) * x1 (-↑x4 * x10)).re) := by
  intro phase series arcs n hlo _ _ _ hhi
  omega
