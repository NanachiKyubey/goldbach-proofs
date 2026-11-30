import Mathlib

private lemma two_mul_sq_le_rpow (r : ℕ) (hr : 1 ≤ r) :
    2 * (r : ℝ) ^ 2 ≤ Real.rpow 2 (16 * (r : ℝ).rpow (49999 / 100000 : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr1
  set z : ℝ := (r : ℝ).rpow (1 / 3 : ℝ)
  have hz1 : 1 ≤ z := Real.one_le_rpow hr1 (by norm_num)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hz3 : z ^ 3 = (r : ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    norm_num
  have hz_le : z ≤ (r : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog_lhs : Real.log (2 * (r : ℝ) ^ 2) ≤ Real.log 2 * (16 * (r : ℝ).rpow (49999 / 100000 : ℝ)) := by
    have hrew : 2 * (r : ℝ) ^ 2 = 2 * z ^ 6 := by rw [← hz3]; ring
    rw [hrew, Real.log_mul two_ne_zero (pow_ne_zero 6 hz_pos.ne'), Real.log_pow]
    have hsub := Real.log_le_sub_one_of_pos hz_pos
    push_cast
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_lhs
  rw [Real.exp_log (by positivity)] at hexp
  change 2 * (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ (16 * (r : ℝ).rpow (49999 / 100000 : ℝ))
  rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem Conjectures.Cuts.Task7569c343b97f80ca7cfcb0e5 :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → x2 ≤ x4.rank ^ (2 : ℕ) → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  classical
  refine ⟨16, by norm_num, fun m n M hm _hn hbool hrank hm_le => ?_⟩
  let i0 : Fin m := ⟨0, hm⟩
  let R : Finset (Fin m) := {i0}
  let U : Finset (Fin n) := Finset.univ
  let C0 : Finset (Fin n) := U.filter (fun j => M i0 j = 0)
  let C1 : Finset (Fin n) := U \ C0
  have hpart : C1.card + C0.card = n := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun j => M i0 j = 0) U)
    simpa [C1, C0, U] using hs
  have hm_real : (m : ℝ) ≤ (M.rank : ℝ) ^ 2 := by exact_mod_cast hm_le
  have hexp := two_mul_sq_le_rpow M.rank hrank
  rcases le_or_gt n (2 * C0.card) with hc0 | hc0
  · refine ⟨R, C0, 0, Or.inl rfl, ?_, ?_⟩
    · have hzero : {p ∈ R.product C0 | M p.1 p.2 ≠ 0}.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hne
        have hp' : p.1 ∈ R ∧ p.2 ∈ C0 := Finset.mem_product.mp hp
        rw [Finset.mem_singleton.mp hp'.1] at hne
        exact hne (Finset.mem_filter.mp hp'.2).2
      rw [hzero, Nat.mul_zero]
      exact Nat.zero_le _
    · have hc0_real : (n : ℝ) ≤ 2 * (C0.card : ℝ) := by exact_mod_cast hc0
      have hR_card : (R.card : ℝ) = 1 := by simp [R]
      rw [hR_card, one_mul]
      nlinarith
  · have hc1 : n ≤ 2 * C1.card := by omega
    refine ⟨R, C1, 1, Or.inr rfl, ?_, ?_⟩
    · have hzero : {p ∈ R.product C1 | M p.1 p.2 ≠ 1}.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hne
        have hp' : p.1 ∈ R ∧ p.2 ∈ C1 := Finset.mem_product.mp hp
        rw [Finset.mem_singleton.mp hp'.1] at hne
        have hj_not0 : M i0 p.2 ≠ 0 := fun h0 => (Finset.mem_sdiff.mp hp'.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        rcases hbool i0 p.2 with h0 | h1
        · exact hj_not0 h0
        · exact hne h1
      rw [hzero, Nat.mul_zero]
      exact Nat.zero_le _
    · have hc1_real : (n : ℝ) ≤ 2 * (C1.card : ℝ) := by exact_mod_cast hc1
      have hR_card : (R.card : ℝ) = 1 := by simp [R]
      rw [hR_card, one_mul]
      nlinarith
