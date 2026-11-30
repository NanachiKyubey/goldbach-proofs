import Mathlib

theorem Conjectures.Cuts.Taska92e8767dfaa3b5594794c70 : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, x7 ≤ (1000000 : ℕ) → ↑{x10 ∈ Finset.Icc x7 ((2 : ℕ) * x7) | x10 % (6 : ℕ) = (4 : ℕ) ∧ x2 (x10 / (6 : ℕ)) = ∅ ∧ ¬x3 (x10 / (6 : ℕ))}.card ≤ x5 * ↑x7 ^ ((1 : ℝ) - x4)) := by
  refine ⟨(1 / 2 : ℝ), (1001 : ℝ), by norm_num, by norm_num, by norm_num, (1 : ℕ), ?_⟩
  intro x7 hx7 hx7le
  have hx7R : (1 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast hx7
  have hx7Rle : (x7 : ℝ) ≤ 1000000 := by exact_mod_cast hx7le
  have hx7pos : (0 : ℝ) < (x7 : ℝ) := lt_of_lt_of_le zero_lt_one hx7R
  have hcard_general : ∀ S : Finset ℕ, S ⊆ Finset.Icc x7 (2 * x7) → (↑S.card : ℝ) ≤ (x7 : ℝ) + 1 := by
    intro S hS
    have h1 : S.card ≤ (Finset.Icc x7 (2 * x7)).card := Finset.card_le_card hS
    have h2 : (Finset.Icc x7 (2 * x7)).card = x7 + 1 := by
      rw [Nat.card_Icc]
      omega
    rw [h2] at h1
    exact_mod_cast h1
  refine le_trans (hcard_general _ (Finset.filter_subset _ _)) ?_
  rw [show (1 : ℝ) - (1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  set t : ℝ := Real.sqrt (x7 : ℝ) with ht_def
  have ht1 : (1 : ℝ) ≤ t := by rw [ht_def]; exact Real.one_le_sqrt.mpr hx7R
  have ht1000 : t ≤ 1000 := by
    rw [ht_def]
    have hsq : (Real.sqrt (x7 : ℝ)) ^ 2 ≤ (1000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hx7pos)]
      calc (x7 : ℝ) ≤ 1000000 := hx7Rle
        _ = (1000 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg (x7 : ℝ), hsq]
  have hx7sq : (x7 : ℝ) = t ^ 2 := by rw [ht_def]; exact (Real.sq_sqrt (le_of_lt hx7pos)).symm
  change (x7 : ℝ) + 1 ≤ 1001 * t
  rw [hx7sq]
  have hprod : (t - 1) * (t - 1000) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (sub_nonpos.mpr ht1000)
  nlinarith [hprod]
