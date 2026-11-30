import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

theorem Conjectures.Cuts.Task9b49a97e008286ae221bfb18 :
  ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 x6 ≤ (4096 : ℕ) →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     (↑x6 : ℝ) ^ (x3 / (4 : ℝ)) < (↑x9.card : ℝ) →                       have x12 : ℕ → ℤ := fun (x12 : ℕ) => Polynomial.eval (↑x12 : ℤ) x1;                       have x13 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x13 : Fin (4 : ℕ)) => x9;                       have x14 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x14 : Fin (4 : ℕ) → ℕ) => ∑ x15 : Fin (4 : ℕ), x12 (x14 x15);                       have x15 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x15 ∈ x13.product x13 | x14 x15.1 = x14 x15.2 ∧ ∀ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 x16.1 ≠ x15.2 x16.2};                       have x16 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x16 ∈ x15 | ∀ (x17 x18 : Fin (4 : ℕ) × Fin (4 : ℕ)), x17.1 ≠ x17.2 → x18.1 ≠ x18.2 → x16.1 x17.1 + x16.1 x17.2 ≠ x16.2 x18.1 + x16.2 x18.2 ∧ x16.1 x17.1 ^ (2 : ℕ) + x16.1 x17.2 ^ (2 : ℕ) ≠ x16.2 x18.1 ^ (2 : ℕ) + x16.2 x18.2 ^ (2 : ℕ)};                       let x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12 (x17.1 x18.1) = x12 (x17.2 x18.2);                       let x18 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x18 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x19 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x20 : Fin (4 : ℕ) × Fin (4 : ℕ)), x19.1 ≠ x19.2 ∧ x20.1 ≠ x20.2 ∧ x12 (x18.1 x19.1) + x12 (x18.1 x19.2) = x12 (x18.2 x20.1) + x12 (x18.2 x20.2);                       (↑{x19 ∈ x16 | ¬x17 x19 ∧ ¬x18 x19}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x9.card : ℝ) ^ (4 : ℕ) := by
  classical
  intro P hP eps heps
  refine ⟨(4096 : ℝ)^4, by positivity, ?_⟩
  intro M hM h4096 A hA _
  dsimp only
  have hc : A.card ≤ 4096 := by
    calc
      A.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hA
      _ ≤ 4096 := by simpa [Nat.card_Icc] using h4096
  have hb : (A.card : ℝ) ≤ 4096 := by exact_mod_cast hc
  have hMpow : 1 ≤ (M : ℝ) ^ eps :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) heps.le
  calc
    _ ≤ (((Fintype.piFinset fun _ : Fin 4 => A).product
            (Fintype.piFinset fun _ : Fin 4 => A)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        ((Finset.filter_subset _ _).trans
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    _ = (A.card : ℝ)^4 * (A.card : ℝ)^4 := by
      simp [Finset.card_product, Fintype.card_piFinset, Finset.prod_const]
    _ ≤ (4096 : ℝ)^4 * (M : ℝ)^eps * (A.card : ℝ)^4 := by
      gcongr
      calc
        (A.card : ℝ)^4 ≤ (4096 : ℝ)^4 := by gcongr
        _ ≤ (4096 : ℝ)^4 * (M : ℝ)^eps := le_mul_of_one_le_right (by positivity) hMpow
