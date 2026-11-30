import Mathlib

theorem Conjectures.Cuts.Task996c8d84ac0835ae2c287e3a :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ x7 ≤ (2 : ℕ), ∀ (x9 : ℝ), (0 : ℝ) < x9 → x9 < (1 : ℝ) → ↑{x12 ∈ {x12 ∈ Finset.Ico (x1 ^ x7 / (2 : ℕ)) (x1 ^ x7) | ∀ x13 < x7, x12 / x1 ^ x13 % x1 ∈ x3 ∧ x12 / x1 ^ x13 % x1 = x12 / x1 ^ (x7 - (1 : ℕ) - x13) % x1} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ≤ x6 * ((1 : ℝ) + ↑{x12 ∈ Finset.Ico (x1 ^ x7 / (2 : ℕ)) (x1 ^ x7) | ∀ x13 < x7, x12 / x1 ^ x13 % x1 ∈ x3 ∧ x12 / x1 ^ x13 % x1 = x12 / x1 ^ (x7 - (1 : ℕ) - x13) % x1}.card) ^ ((1 : ℝ) - x9)) := by
  change (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), x8 ≤ (2 : ℕ) → ∀ (x6 : ℝ), (0 : ℝ) < x6 → x6 < (1 : ℝ) → (↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card : ℝ) ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1}.card) ^ ((1 : ℝ) - x6))
  intro x1 hx1 x3 _hx3sub _hx3card
  refine ⟨((x1 ^ 2 : ℕ) : ℝ) + 1, by positivity, fun x8 hk x6 _hx60 hx61 => ?_⟩
  let S := {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1}
  have hcard_nat : {x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x1 ^ 2 := by
    refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
    refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
    rw [Nat.card_Ico]; exact le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) hk)
  have hcard_real : (↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card : ℝ) ≤ ((x1 ^ 2 : ℕ) : ℝ) + 1 := by
    have hr : (↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card : ℝ) ≤ ((x1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    linarith
  have hbase_ge1 : (1 : ℝ) ≤ (1 : ℝ) + (S.card : ℝ) := by
    have : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
    linarith
  have hrpow_ge1 : (1 : ℝ) ≤ ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1}.card) ^ ((1 : ℝ) - x6) := Real.one_le_rpow hbase_ge1 (by linarith)
  have hC_nn : (0 : ℝ) ≤ ((x1 ^ 2 : ℕ) : ℝ) + 1 := by positivity
  nlinarith
