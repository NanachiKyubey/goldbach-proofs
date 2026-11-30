import Mathlib

theorem Conjectures.Cuts.Task1a7e94ca94d6edbbbfe77fd8 : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → x1 ≤ (1000000 : ℕ) → ↑{x4 ∈ Finset.Icc (4 : ℕ) (x1 / (2 : ℕ)) | Even x4 ∧ ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)), ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧ ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧ ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ (1000000 : ℝ) * ↑x1 ^ ((1 : ℝ) - (1 / 10000 : ℝ))) := by
  intro x1 hx hmax
  have hinterval : (Finset.Icc 4 (x1 / 2)).card ≤ 1000000 := by
    rw [Nat.card_Icc]
    omega
  have hbase : (1 : ℝ) ≤ x1 := by
    exact_mod_cast (show 1 ≤ x1 by omega)
  have hpow : (1 : ℝ) ≤ (x1 : ℝ) ^ ((1 : ℝ) - 1 / 10000) :=
    Real.one_le_rpow hbase (by norm_num)
  apply le_trans (b := (1000000 : ℝ))
  · exact_mod_cast (Finset.card_filter_le _ _).trans hinterval
  · linarith only [hpow]
