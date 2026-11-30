import Mathlib

theorem Conjectures.Cuts.Task03108c9ed43154f85f6a39ac : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / ↑x3 + ((1 : ℝ) / ((20 : ℝ) * Real.log x1 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x1 ^ (4 : ℕ))) ≤ ∑ x3 ∈ Finset.range (⌊x1⌋₊ + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3 + 6836e-9 / Real.log x1) := by
  intro x hx
  have hlog : (100:ℝ) < Real.log x := by
    rw [← Real.log_exp (100:ℝ)]
    exact Real.log_lt_log (Real.exp_pos 100) hx
  have hlogpos : (0:ℝ) < Real.log x := by linarith
  have hsum : (∑ x3 ∈ Finset.range ⌈x⌉₊ with Nat.Prime x3, (1:ℝ)/↑x3)
      ≤ ∑ x3 ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime x3, (1:ℝ)/↑x3 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.range_mono (Nat.ceil_le_floor_add_one x)))
      (fun i _ _ => by positivity)
  have hAx : (1:ℝ)/((20:ℝ)*Real.log x^3) + (3:ℝ)/((16:ℝ)*Real.log x^4) ≤ 6836e-9/Real.log x := by
    rw [← mul_le_mul_iff_of_pos_left hlogpos]
    have hexpand : Real.log x * (6836e-9 / Real.log x) = 6836e-9 := by field_simp
    rw [hexpand]
    have hLAeq : Real.log x * ((1:ℝ)/((20:ℝ)*Real.log x^3) + (3:ℝ)/((16:ℝ)*Real.log x^4))
        = 1/(20*(Real.log x)^2) + 3/(16*(Real.log x)^3) := by field_simp
    rw [hLAeq]
    have h1 : 1/(20*(Real.log x)^2) ≤ 1/(20*(100:ℝ)^2) :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [hlog])
    have h5 : 1/(16*(Real.log x)^3) ≤ 1/(16*(100:ℝ)^3) :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [hlog])
    have h4 : 3/(16*(Real.log x)^3) ≤ 3/(16*(100:ℝ)^3) := by
      calc 3/(16*(Real.log x)^3) = 3 * (1/(16*(Real.log x)^3)) := by ring
        _ ≤ 3 * (1/(16*(100:ℝ)^3)) := by linarith
        _ = 3/(16*(100:ℝ)^3) := by ring
    have hnum : 1/(20*(100:ℝ)^2) + 3/(16*(100:ℝ)^3) ≤ 6836e-9 := by norm_num
    linarith
  linarith
