import Mathlib
import Conjectures.Goldbach.ContinuousParseval

theorem Conjectures.Cuts.Taskd0704b2852f060dbae134551 : (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → (1 : ℝ) / ((2304 : ℝ) * ((1 : ℝ) + Real.log ↑x2 ^ (2 : ℕ))) * ∫ (x5 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x6 ∈ Finset.range (x2 + (1 : ℕ)), (if x6 ^ (3 : ℕ) ≤ x2 then ↑(0 : ℝ) else if Nat.Prime x6 then ↑(Real.log ↑x6) else (0 : ℂ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x6 * x5)) * Complex.I)‖ ^ (2 : ℕ) ≤ ↑x2 / (11520 : ℝ)) := by
  refine ⟨2 ^ 20, fun n hn _ => ?_⟩
  let w : ℕ → ℝ := fun k => if k ^ 3 ≤ n then 0 else if Nat.Prime k then Real.log (k : ℝ) else 0
  have hparseval :
      (∫ (x5 : ℝ) in (0 : ℝ)..(1 : ℝ),
        ‖∑ x6 ∈ Finset.range (n + 1),
          (if x6 ^ 3 ≤ n then ↑(0 : ℝ) else if Nat.Prime x6 then ↑(Real.log ↑x6) else (0 : ℂ)) *
            Complex.exp (↑((2 : ℝ) * Real.pi * (↑x6 * x5)) * Complex.I)‖ ^ 2) =
      ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 := by
    have hcp := Conjectures.Goldbach.ContinuousParseval n w
    refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) hcp
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    dsimp [w]
    split_ifs <;> simp
  have hw_le :
      (∑ k ∈ Finset.range (n + 1), (w k) ^ 2) ≤
      Real.log (n : ℝ) * ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [w]
    by_cases hp : Nat.Prime k
    · simp only [hp, ite_true]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp.one_le
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hp.pos
      have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
      have hlog_mono : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hk_pos (by exact_mod_cast hkn)
      split_ifs
      · rw [sq, zero_mul]
        exact mul_nonneg (hlogk_nonneg.trans hlog_mono) hlogk_nonneg
      · rw [sq]
        exact mul_le_mul_of_nonneg_right hlog_mono hlogk_nonneg
    · simp [hp]
  have htheta_le :
      (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤ (n : ℝ) * Real.log 4 := by
    have hsum_eq :
        (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) =
        Real.log (primorial n : ℝ) := by
      unfold primorial
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    rw [hsum_eq]
    have hprim_pos : (0 : ℝ) < (primorial n : ℝ) := Nat.cast_pos.mpr (primorial_pos n)
    have hprim_le : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
    calc
      Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprim_pos hprim_le
      _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n
  have hlog4_le : Real.log 4 ≤ 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
      have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    calc
      Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) he2
      _ = 2 := Real.log_exp 2
  have hlogn_ge : 10 ≤ Real.log (n : ℝ) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hexp_half_pos : 0 < Real.exp (1 / 2) := Real.exp_pos (1 / 2)
    have hexp_mul : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hexp_half_le : Real.exp (1 / 2) ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hhalf hexp_half_pos.le
      linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      calc
        (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp (1 / 2)).symm
        _ ≤ Real.log 2 := Real.log_le_log hexp_half_pos hexp_half_le
    have hn_cast : ((2 : ℝ) ^ 20) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_pow : Real.log ((2 : ℝ) ^ 20) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hn_cast
    rw [Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  have henergy_le :
      (∑ k ∈ Finset.range (n + 1), (w k) ^ 2) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
    have htheta2 :
        (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤ 2 * (n : ℝ) := by
      nlinarith
    calc
      (∑ k ∈ Finset.range (n + 1), (w k) ^ 2) ≤
          Real.log (n : ℝ) * ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) := hw_le
      _ ≤ Real.log (n : ℝ) * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left htheta2 hlogn_nonneg
      _ = 2 * (n : ℝ) * Real.log (n : ℝ) := by ring
  rw [hparseval]
  have hden_pos : (0 : ℝ) < 2304 * (1 + Real.log (n : ℝ) ^ 2) := by positivity
  have hfac_nonneg : (0 : ℝ) ≤ 1 / (2304 * (1 + Real.log (n : ℝ) ^ 2)) := by positivity
  calc
    (1 : ℝ) / (2304 * (1 + Real.log (n : ℝ) ^ 2)) * ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 ≤
        (1 : ℝ) / (2304 * (1 + Real.log (n : ℝ) ^ 2)) * (2 * (n : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left henergy_le hfac_nonneg
    _ = (2 * (n : ℝ) * Real.log (n : ℝ)) / (2304 * (1 + Real.log (n : ℝ) ^ 2)) :=
      one_div_mul_eq_div _ _
    _ ≤ (n : ℝ) / 11520 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 11520)]
      have hquad : 2 * Real.log (n : ℝ) * 11520 ≤ 2304 * (1 + Real.log (n : ℝ) ^ 2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hlogn_ge) hlogn_nonneg]
      have hmul_n := mul_le_mul_of_nonneg_left hquad hn_nonneg
      linarith
