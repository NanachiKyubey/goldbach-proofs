import Mathlib

theorem Conjectures.Cuts.Task76b5e9e99b9f25a65fd838d8 : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); (∀ (x2 x3 : ℕ), Nat.Prime x2 → ∃ x5 ∈ Finset.range x2, ¬x2 ∣ ((6 : ℕ) * x5 + (5 : ℕ)) * ((6 : ℕ) * x5 + (7 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (5 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (7 : ℕ))) →   ∀ (x3 : ℝ),     (0 : ℝ) < x3 →       x3 < (1 : ℝ) →         ∀ (x6 : ℝ),           (0 : ℝ) < x6 →             ∃ (x8 : ℕ),               ∀ (x9 : ℕ),                 x8 ≤ x9 →                   x9 ≤ (10 : ℕ) ^ (6 : ℕ) →                     have x12 : ℕ := x9.sqrt / (12 : ℕ);                     let x13 : ℕ → Prop := fun (x13 : ℕ) => x13 % (6 : ℕ) = (4 : ℕ) ∧ {x14 ∈ Finset.Icc (((x13 - (10 : ℕ)) / (6 : ℕ) + (1 : ℕ)) / (2 : ℕ) - x12) ((x13 - (10 : ℕ)) / (6 : ℕ) / (2 : ℕ) + x12) | x14 ≤ (x13 - (10 : ℕ)) / (6 : ℕ) ∧ x1 ((6 : ℕ) * x14 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * ((x13 - (10 : ℕ)) / (6 : ℕ) - x14) + (5 : ℕ))}.card = (0 : ℕ);                     ↑(Finset.filter x13 (Finset.Icc x9 ((2 : ℕ) * x9))).card ≤ x6 * ↑x9 ^ ((1 : ℝ) - x3)) := by
  intro chen admissible exponent hpos hsmall factor hfactor
  refine ⟨1000001, ?_⟩
  intro n hlo hhi
  omega
