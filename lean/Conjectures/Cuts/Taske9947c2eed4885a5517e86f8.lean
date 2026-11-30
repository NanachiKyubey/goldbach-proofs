import Mathlib

theorem Conjectures.Cuts.Taske9947c2eed4885a5517e86f8 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 < (1 : ℝ) → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), (↑x6 + (1 : ℝ)) * ↑(x6.choose x7) * x1 ^ x6 ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4)) := by
  intro ρ hρ hρOne
  let δ : ℝ := (1 - ρ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδOne : δ < 1 := by dsimp [δ]; linarith
  let q : ℝ := ρ * (2 : ℝ) ^ δ
  have hq : 0 < q := by dsimp [q]; positivity
  have hqOne : q < 1 := by
    apply (Real.log_neg_iff hq).mp
    have hlogTwo : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    dsimp [q]
    rw [Real.log_mul hρ.ne' (by positivity : (2 : ℝ) ^ δ ≠ 0),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hδLog := mul_le_mul_of_nonneg_left hlogTwo hδ.le
    linarith [Real.log_le_sub_one_of_pos hρ, show δ = (1 - ρ) / 2 from rfl]
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq] using hqOne
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) := by
    simpa only [add_mul, one_mul, pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).add
        (summable_geometric_of_lt_one hq.le hqOne)
  have hnonneg (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * q ^ n := by positivity
  let C : ℝ := 1 + ∑' n : ℕ, ((n : ℝ) + 1) * q ^ n
  have hC : 0 < C := by
    have hzero := hsum.le_tsum 0 (fun i _ => hnonneg i)
    norm_num at hzero
    dsimp [C]
    linarith
  refine ⟨δ, C, hδ, hδOne, hC, ?_⟩
  intro n j
  let m : ℝ := n.choose j
  change ((n : ℝ) + 1) * m * ρ ^ n ≤ C * (1 + m) ^ (1 - δ)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hexp : 0 ≤ 1 - δ := by linarith
  have hmBound : m ≤ (2 : ℝ) ^ n := by
    change (n.choose j : ℝ) ≤ (2 : ℝ) ^ n
    exact_mod_cast Nat.choose_le_two_pow n j
  have hmδ : m ^ δ ≤ ((2 : ℝ) ^ δ) ^ n := by
    calc
      _ ≤ ((2 : ℝ) ^ n) ^ δ := Real.rpow_le_rpow hm hmBound hδ.le
      _ = ((2 : ℝ) ^ δ) ^ n := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (n : ℝ) δ, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hdecay : m ^ δ * ρ ^ n ≤ q ^ n := by
    dsimp [q]
    rw [mul_pow, mul_comm (ρ ^ n)]
    exact mul_le_mul_of_nonneg_right hmδ (by positivity)
  have hfactor : m ^ (1 - δ) * m ^ δ = m := by
    rw [← Real.rpow_add_of_nonneg hm hexp hδ.le, sub_add_cancel, Real.rpow_one]
  have hterm : ((n : ℝ) + 1) * q ^ n ≤ C := by
    have hle := hsum.le_tsum n (fun i _ => hnonneg i)
    dsimp [C]
    linarith
  calc
    _ = ((n : ℝ) + 1) * (m ^ (1 - δ) * m ^ δ) * ρ ^ n := by rw [hfactor]
    _ = m ^ (1 - δ) * (((n : ℝ) + 1) * (m ^ δ * ρ ^ n)) := by ring
    _ ≤ m ^ (1 - δ) * (((n : ℝ) + 1) * q ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdecay (by positivity)) (by positivity)
    _ ≤ m ^ (1 - δ) * C := mul_le_mul_of_nonneg_left hterm (by positivity)
    _ ≤ (1 + m) ^ (1 - δ) * C :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm (by linarith) hexp) hC.le
    _ = _ := mul_comm _ _
