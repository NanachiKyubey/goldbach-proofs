import Mathlib

theorem Conjectures.Cuts.Task68b3cdaa0890e1bd6adaa3f3 :
    have x1 : ℕ → Bool := fun (x1 : ℕ) => Decidable.decide (Nat.Prime ((6 : ℕ) * x1 + (5 : ℕ)) ∧ ((6 : ℕ) * x1 + (7 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)); let x2 : ℕ → Prop := fun (x2 : ℕ) => (1 : ℕ) ≤ x2 ∧ ¬(Nat.Prime ((6 : ℕ) * x2 ^ (3 : ℕ) + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x2 ^ (3 : ℕ) + (1 : ℕ))) ∧ {x3 ∈ Finset.range ((x2 ^ (3 : ℕ) - (1 : ℕ)) / (2 : ℕ) + (1 : ℕ)) | x1 x3 = Bool.true ∧ x1 (x2 ^ (3 : ℕ) - (1 : ℕ) - x3) = Bool.true}.card = (0 : ℕ); ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → x6 ≤ (1000000 : ℕ) → ↑(Finset.filter x2 (Finset.Icc x6 ((2 : ℕ) * x6))).card ≤ x4 * ↑x6 ^ ((1 : ℝ) - x3) := by
  refine ⟨(1 : ℝ) / 2, (1 : ℝ), by norm_num, by norm_num, by norm_num, 1000001, ?_⟩
  intro x6 h1 h2
  omega
