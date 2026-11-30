import Mathlib

theorem Conjectures.Cuts.Task967834d418336feb4201f025 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) ≤ (↑x6 : ℝ) ^ (2 / 3 : ℝ) → (↑{x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (0 : ℕ)) := by
  intro x1 hx1 hx1'
  refine ⟨2, by norm_num, 1, ?_⟩
  intro x6 x7 hx6 hx7 hpow hsqrt hshort
  rw [pow_zero, div_one]
  have hx7ge1 : 1 ≤ x7 := by
    have h1 : (1 : ℝ) ≤ (↑x6 : ℝ) := by exact_mod_cast hx6
    have h2 : (1 : ℝ) ≤ (↑x6 : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have h3 : (1 : ℝ) ≤ (↑x7 : ℝ) := le_trans h2 hsqrt
    exact_mod_cast h3
  have hsub : {x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card} ⊆ Finset.Icc (x6 - x7) x6 :=
    Finset.filter_subset _ _
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hval : x6 + 1 - (x6 - x7) = x7 + 1 := by omega
  rw [hval] at hcard
  have hcast : (↑{x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ ((x7 + 1 : ℕ) : ℝ) :=
    (Nat.cast_le (α := ℝ)).mpr hcard
  have hh : ((x7 + 1 : ℕ) : ℝ) = (↑x7 : ℝ) + 1 := by push_cast; ring
  have h2x : (↑x7 : ℝ) + 1 ≤ 2 * (↑x7 : ℝ) := by
    have : (1 : ℝ) ≤ (↑x7 : ℝ) := by exact_mod_cast hx7ge1
    linarith
  linarith
