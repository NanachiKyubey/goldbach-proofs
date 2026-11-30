import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Cuts.Task560d9b053756f47892948e97 : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   ↑x8.card ≤ (5 : ℝ) →                     have x11 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑↑(x11 x12)) x1;                     have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                     have x13 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x13 ∈ x12 | x11 x13.1 = x11 x13.2};                     ↑{x14 ∈ x13 | ∀ (x15 x16 : Fin (3 : ℕ)), x14.1 x15 ≠ x14.2 x16}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  intro P _ ε hε
  refine ⟨125, by norm_num, ?_⟩
  intro M hM A _ hA_up
  let w : (Fin 3 → ↥A) → ℤ := fun u => ∑ i : Fin 3, Polynomial.eval (↑(↑(u i) : ℕ) : ℤ) P
  let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
  let E : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := {z ∈ U | w z.1 = w z.2}
  let S : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := {z ∈ E | ∀ i j : Fin 3, z.1 i ≠ z.2 j}
  change (S.card : ℝ) ≤ (125 : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ)
  have hcard_nat : S.card ≤ A.card ^ 3 * A.card ^ 3 := by
    calc
      S.card ≤ U.card := Finset.card_le_univ S
      _ = Fintype.card ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.card_univ
      _ = A.card ^ 3 * A.card ^ 3 := by
        simp [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have hcard_real : (S.card : ℝ) ≤ (A.card : ℝ) ^ (3 : ℕ) * (A.card : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast hcard_nat
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    have : (1 : ℕ) ≤ M := by omega
    exact_mod_cast this
  have hMrpow : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM_one hε.le
  have hA_nonneg : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hpow3 : (A.card : ℝ) ^ (3 : ℕ) ≤ (125 : ℝ) * (M : ℝ) ^ ε := by
    calc
      (A.card : ℝ) ^ (3 : ℕ) ≤ (5 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hA_nonneg hA_up 3
      _ = (125 : ℝ) * 1 := by norm_num
      _ ≤ (125 : ℝ) * (M : ℝ) ^ ε := mul_le_mul_of_nonneg_left hMrpow (by norm_num)
  calc
    (S.card : ℝ) ≤ (A.card : ℝ) ^ (3 : ℕ) * (A.card : ℝ) ^ (3 : ℕ) := hcard_real
    _ ≤ ((125 : ℝ) * (M : ℝ) ^ ε) * (A.card : ℝ) ^ (3 : ℕ) :=
      mul_le_mul_of_nonneg_right hpow3 (by positivity)
