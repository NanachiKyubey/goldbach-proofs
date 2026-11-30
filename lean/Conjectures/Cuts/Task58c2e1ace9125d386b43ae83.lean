import Mathlib

namespace Conjectures.Cuts.Task58c2e1ace9125d386b43ae83_aux

end Conjectures.Cuts.Task58c2e1ace9125d386b43ae83_aux

theorem Conjectures.Cuts.Task58c2e1ace9125d386b43ae83 :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ x7 ≤ (2 : ℕ), ∀ (x9 : ℝ), (0 : ℝ) < x9 → x9 < (1 : ℝ) → ↑{x12 ∈ {x12 ∈ Finset.range (x1 ^ x7 / (2 : ℕ)) | ∀ x13 < x7, x12 / x1 ^ x13 % x1 ∈ x3} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ x13.dist (x12 - x13) ^ (3 : ℕ) ≤ x12 ^ (2 : ℕ)}.card ≤ x6 * ((1 : ℝ) + ↑{x12 ∈ Finset.range (x1 ^ x7 / (2 : ℕ)) | ∀ x13 < x7, x12 / x1 ^ x13 % x1 ∈ x3}.card) ^ ((1 : ℝ) - x9) := by
  intro x1 hx1 x3 _ _
  refine ⟨((x1 : ℝ) ^ 2), by positivity, ?_⟩
  intro x7 hx7 x9 _ hx9
  set A := {x12 ∈ Finset.range (x1 ^ x7 / (2 : ℕ)) | ∀ x13 < x7, x12 / x1 ^ x13 % x1 ∈ x3}
  set E := {x12 ∈ A | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ x13.dist (x12 - x13) ^ (3 : ℕ) ≤ x12 ^ (2 : ℕ)}
  have hE : E.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hA : A.card ≤ (x1 ^ x7 / 2) := by
    calc A.card ≤ (Finset.range (x1 ^ x7 / 2)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = x1 ^ x7 / 2 := Finset.card_range _
  have hpow : x1 ^ x7 ≤ x1 ^ 2 := Nat.pow_le_pow_right (by omega) hx7
  have hcard : E.card ≤ x1 ^ 2 := by omega
  have hcast : ((E.card : ℕ) : ℝ) ≤ ((x1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
  have hsq : ((x1 ^ 2 : ℕ) : ℝ) = ((x1 : ℝ) ^ 2) := by push_cast; ring
  rw [hsq] at hcast
  have hbase : (1 : ℝ) ≤ 1 + ((A.card : ℕ) : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hrpow : (1 : ℝ) ≤ (1 + ((A.card : ℕ) : ℝ)) ^ ((1 : ℝ) - x9) :=
    Real.one_le_rpow hbase (by linarith)
  have hmul : ((x1 : ℝ) ^ 2) ≤ ((x1 : ℝ) ^ 2) * (1 + ((A.card : ℕ) : ℝ)) ^ ((1 : ℝ) - x9) := by
    simpa using mul_le_mul_of_nonneg_left hrpow (sq_nonneg (x1 : ℝ))
  linarith
