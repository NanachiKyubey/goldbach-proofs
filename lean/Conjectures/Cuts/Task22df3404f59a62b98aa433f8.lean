import Mathlib

theorem Conjectures.Cuts.Task22df3404f59a62b98aa433f8 : (have x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; have x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, x5 ≤ (2 : ℕ) → (↑{x8 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x8 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x8 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  intros
  refine ⟨((1 / 2 : ℝ)), (by norm_num : (0 : ℝ) < 1 / 2), (by norm_num : (1 / 2 : ℝ) < 1), _, fun k h1 h2 => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h2) h1) (Nat.lt_irrefl _)⟩
