import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Cuts.Taskac0e89c0fe5e4dc41c690b7d : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   (6 : ℝ) ≤ (↑x8.card : ℝ) →                     (↑x8.card : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / (4 : ℝ)) →                       have x12 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x12 : Fin (3 : ℕ) → ↥x8) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(↑(x12 x13) : ℕ) : ℤ) x1;                       have x13 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                       have x14 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x14 ∈ x13 | x12 x14.1 = x12 x14.2};                       (↑{x15 ∈ x14 | ∀ (x16 x17 : Fin (3 : ℕ)), x15.1 x16 ≠ x15.2 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (3 : ℕ)) := by
  intro P _ ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro M hM A _ _ hA_up
  let w : (Fin 3 → ↥A) → ℤ := fun u => ∑ i : Fin 3, Polynomial.eval (↑(↑(u i) : ℕ) : ℤ) P
  let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
  let E : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := {z ∈ U | w z.1 = w z.2}
  let S : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := {z ∈ E | ∀ i j : Fin 3, z.1 i ≠ z.2 j}
  change (S.card : ℝ) ≤ (1 : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ)
  have hcard_nat : S.card ≤ A.card ^ 3 * A.card ^ 3 := by
    calc
      S.card ≤ U.card := Finset.card_le_univ S
      _ = Fintype.card ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.card_univ
      _ = A.card ^ 3 * A.card ^ 3 := by
        simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hcard_real : (S.card : ℝ) ≤ (A.card : ℝ) ^ (3 : ℕ) * (A.card : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast hcard_nat
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    have : (1 : ℕ) ≤ M := by omega
    exact_mod_cast this
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by positivity
  have hA_nonneg : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hpow3 : (A.card : ℝ) ^ (3 : ℕ) ≤ (M : ℝ) ^ ε := by
    calc
      (A.card : ℝ) ^ (3 : ℕ) ≤ ((M : ℝ) ^ (ε / 4)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ hA_nonneg hA_up 3
      _ = (M : ℝ) ^ ((ε / 4) * (3 : ℝ)) := by
        rw [← Real.rpow_natCast ((M : ℝ) ^ (ε / 4)) 3, ← Real.rpow_mul hM_nonneg]
        norm_num
      _ ≤ (M : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hM_one (by linarith)
  calc
    (S.card : ℝ) ≤ (A.card : ℝ) ^ (3 : ℕ) * (A.card : ℝ) ^ (3 : ℕ) := hcard_real
    _ ≤ (M : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ) :=
      mul_le_mul_of_nonneg_right hpow3 (by positivity)
    _ = (1 : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ) := by ring
