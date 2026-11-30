import Mathlib

theorem Conjectures.Cuts.Task1624306abe338b868955b4d5 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (1 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   have x9 : ℕ → Prop := fun (x9 : ℕ) =>                     have x10 : ℤ := (2 : ℤ) * Polynomial.eval (↑x9 : ℤ) x1;                     ¬∃ (x11 : ℕ) (x12 : ℕ), Nat.Prime x11 ∧ Nat.Prime x12 ∧ (↑x11 : ℤ) + (↑x12 : ℤ) = x10 ∧ |(↑x11 : ℤ) - (↑x12 : ℤ)| ^ (3 : ℕ) ≤ x10 ^ (2 : ℕ);                   (↑{x10 : ℕ | x10 ∈ Finset.Icc (1 : ℕ) x7 ∧ x9 x10}.ncard : ℝ) ≤ x6 * (↑x7 : ℝ) ^ ((5 / 8 : ℝ) + x4)) := by
  intro P _ _ ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro M hM
  rw [one_mul]
  have count_le (S : Finset ℕ) (p : ℕ → Prop) :
      (({n : ℕ | n ∈ S ∧ p n}.ncard : ℕ) : ℝ) ≤ (((S : Set ℕ).ncard : ℕ) : ℝ) := by
    have hsub : {n : ℕ | n ∈ S ∧ p n} ⊆ (S : Set ℕ) := fun _ h => h.1
    exact_mod_cast Set.ncard_le_ncard hsub
  calc
    _ ≤ ((((Finset.Icc 1 M : Finset ℕ) : Set ℕ).ncard : ℕ) : ℝ) := count_le _ _
    _ = (M : ℝ) ^ (1 : ℝ) := by simp
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by linarith)
