import Conjectures.Cuts.Taskc1374e5a144c390fd55782fc

-- Restrict the verified cubic collision bound from PR 4822 to exponents at most one.

theorem Conjectures.Cuts.Task2b9de01c4ee4539c07c3e300 : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree = (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (1 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x7 * ↑x8 ^ x4 * ↑x10.card ^ (4 : ℕ)) := by
  intro P hdeg hcubic e he _
  exact Conjectures.Cuts.Taskc1374e5a144c390fd55782fc P hdeg hcubic e he
