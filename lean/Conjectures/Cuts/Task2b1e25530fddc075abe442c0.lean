import Mathlib

theorem Conjectures.Cuts.Task2b1e25530fddc075abe442c0 : (∀ (x1 : ℝ), (3000 : ℝ) ≤ x1 → x1 * (379.6 * (x1 / 5.573412) ^ (152 / 100 : ℝ) * Real.exp (-(1.89 * √(x1 / 5.573412)))) ≤ 9e-7) := by
  intro x hx
  have hR : (0:ℝ) < 5.573412 := by norm_num
  have hx0 : (0:ℝ) < x := by linarith
  set t : ℝ := x / 5.573412 with ht
  have ht0 : (0:ℝ) < t := div_pos hx0 hR
  have hxt : x = 5.573412 * t := by
    rw [ht]
    field_simp
  have ht538 : (538.25:ℝ) ≤ t := by
    rw [ht, le_div_iff₀ hR]
    nlinarith
  set s : ℝ := Real.sqrt t with hs
  have hs0 : (0:ℝ) < s := Real.sqrt_pos.mpr ht0
  have hs23 : (23.2:ℝ) ≤ s := by
    have h1 : Real.sqrt (538.25:ℝ) ≤ s := by
      rw [hs]
      exact Real.sqrt_le_sqrt ht538
    have h2 : (23.2:ℝ) ≤ Real.sqrt 538.25 := by
      have hsq : (23.2:ℝ)^2 ≤ (538.25:ℝ) := by norm_num
      calc (23.2:ℝ) = Real.sqrt ((23.2:ℝ)^2) := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
        _ ≤ Real.sqrt 538.25 := Real.sqrt_le_sqrt hsq
    linarith
  have hsq : s^2 = t := Real.sq_sqrt (le_of_lt ht0)
  have e1 : (2.718:ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hsum075 : (2.1015:ℝ) ≤ Real.exp (0.75:ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (0.75:ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hsum025 : (1.2838:ℝ) ≤ Real.exp (0.25:ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (0.25:ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hsum08 : (2.2053:ℝ) ≤ Real.exp (0.8:ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (0.8:ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hE6 : Real.exp (6:ℝ) = (Real.exp 1)^6 := by
    simp
  have hE3 : Real.exp (3:ℝ) = (Real.exp 1)^3 := by
    simp
  have hE18 : Real.exp (18:ℝ) = (Real.exp 1)^18 := by
    simp
  have hbase6 : (403:ℝ) ≤ (2.718:ℝ)^6 := by norm_num
  have hpow6 : (403:ℝ) ≤ (Real.exp 1)^6 := le_trans hbase6 (pow_le_pow_left₀ (by norm_num) (le_of_lt e1) 6)
  have hbase3 : (20:ℝ) ≤ (2.718:ℝ)^3 := by norm_num
  have hpow3 : (20:ℝ) ≤ (Real.exp 1)^3 := le_trans hbase3 (pow_le_pow_left₀ (by norm_num) (le_of_lt e1) 3)
  have hpow18 : (65450827:ℝ) ≤ (Real.exp 1)^18 := by
    have hcube : ((Real.exp 1)^6)^3 = (Real.exp 1)^18 := by ring
    rw [← hcube]
    calc (65450827:ℝ) = (403:ℝ)^3 := by norm_num
      _ ≤ ((Real.exp 1)^6)^3 := pow_le_pow_left₀ (by norm_num) hpow6 3
  have hexp175 : (5.573412:ℝ) ≤ Real.exp (1.75:ℝ) := by
    have hsplit : Real.exp (1.75:ℝ) = Real.exp 1 * Real.exp (0.75:ℝ) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsplit]
    nlinarith [e1, hsum075]
  have hexp61 : (379.6:ℝ) ≤ Real.exp (6.1:ℝ) := by
    have hmono : Real.exp (6:ℝ) ≤ Real.exp (6.1:ℝ) := Real.exp_le_exp.mpr (by norm_num)
    rw [hE6] at hmono
    linarith
  have hexp325 : (23.2:ℝ) ≤ Real.exp (3.25:ℝ) := by
    have hsplit : Real.exp (3.25:ℝ) = Real.exp 3 * Real.exp (0.25:ℝ) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsplit, hE3]
    nlinarith [hpow3, hsum025]
  have hexp198 : (1111112:ℝ) ≤ Real.exp (19.8:ℝ) := by
    have hmono : Real.exp (18:ℝ) ≤ Real.exp (19.8:ℝ) := Real.exp_le_exp.mpr (by norm_num)
    rw [hE18] at hmono
    linarith
  have hlogR : Real.log 5.573412 ≤ 1.75 := (Real.log_le_iff_le_exp hR).mpr hexp175
  have hlogB : Real.log 379.6 ≤ 6.1 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp61
  have hlog23 : Real.log 23.2 ≤ 3.25 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp325
  have hlogsm : Real.log s ≤ 3.25 + (s - 23.2)/23.2 := by
    have h := Real.log_le_sub_one_of_pos (x := s/23.2) (by positivity)
    have hmul : Real.log s = Real.log 23.2 + Real.log (s/23.2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      field_simp
    have hstep : Real.log 23.2 + Real.log (s/23.2) ≤ 3.25 + (s/23.2 - 1) := by linarith
    have heq : (3.25:ℝ) + (s/23.2 - 1) = 3.25 + (s - 23.2)/23.2 := by
      field_simp
    linarith
  have hlogt : Real.log t = 2 * Real.log s := by
    have hl : Real.log s = Real.log t / 2 := by
      rw [hs]
      exact Real.log_sqrt (le_of_lt ht0)
    rw [hl]
    ring
  have hpowpos : (0:ℝ) < t ^ (152/100:ℝ) := Real.rpow_pos_of_pos ht0 _
  have hgpos : 0 < x * (379.6 * t ^ (152/100:ℝ) * Real.exp (-(1.89 * s))) := by positivity
  have hne1 : (5.573412 * t) ≠ 0 := by positivity
  have hne3 : (379.6 * t ^ (152/100:ℝ)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    exact ne_of_gt hpowpos
  have hne4 : Real.exp (-(1.89 * s)) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hne2 : (379.6 * t ^ (152/100:ℝ) * Real.exp (-(1.89 * s))) ≠ 0 := by
    refine mul_ne_zero hne3 hne4
  have hlogg : Real.log (x * (379.6 * t ^ (152/100:ℝ) * Real.exp (-(1.89 * s))))
      = Real.log 5.573412 + Real.log 379.6 + (252/100) * Real.log t - 1.89 * s := by
    have g1 : Real.log (x * (379.6 * t ^ (152/100:ℝ) * Real.exp (-(1.89 * s))))
        = Real.log x + Real.log (379.6 * t ^ (152/100:ℝ) * Real.exp (-(1.89 * s))) :=
      Real.log_mul (ne_of_gt hx0) hne2
    have g2 : Real.log (379.6 * t ^ (152/100:ℝ) * Real.exp (-(1.89 * s)))
        = Real.log (379.6 * t ^ (152/100:ℝ)) + Real.log (Real.exp (-(1.89 * s))) :=
      Real.log_mul hne3 hne4
    have g3 : Real.log (379.6 * t ^ (152/100:ℝ))
        = Real.log 379.6 + Real.log (t ^ (152/100:ℝ)) :=
      Real.log_mul (by norm_num) (ne_of_gt hpowpos)
    have g4 : Real.log (t ^ (152/100:ℝ)) = (152/100) * Real.log t := Real.log_rpow ht0 _
    have g5 : Real.log (Real.exp (-(1.89 * s))) = -(1.89 * s) := Real.log_exp _
    have g6 : Real.log x = Real.log 5.573412 + Real.log t := by
      rw [hxt]
      exact Real.log_mul (by norm_num) (ne_of_gt ht0)
    rw [g1, g2, g3, g4, g5, g6]
    ring
  have hkey : Real.log (x * (379.6 * t ^ (152/100:ℝ) * Real.exp (-(1.89 * s)))) ≤ -19 := by
    rw [hlogg, hlogt]
    have h5 : (5.04:ℝ) * Real.log s ≤ 16.38 + (63/290) * (s - 23.2) := by
      have h1 : (0:ℝ) ≤ (5.04:ℝ) := by norm_num
      have h2 := mul_le_mul_of_nonneg_left hlogsm h1
      have heq : (5.04:ℝ) * (3.25 + (s - 23.2)/23.2) = 16.38 + (63/290) * (s - 23.2) := by
        field_simp
        ring
      linarith
    linarith [hlogR, hlogB, h5, hs23]
  have hg_le : x * (379.6 * t ^ (152/100:ℝ) * Real.exp (-(1.89 * s))) ≤ Real.exp (-19) :=
    (Real.log_le_iff_le_exp hgpos).mp hkey
  have hexp19 : (1111112:ℝ) ≤ Real.exp (19:ℝ) := by
    have hmono : Real.exp (18:ℝ) ≤ Real.exp (19:ℝ) := Real.exp_le_exp.mpr (by norm_num)
    rw [hE18] at hmono
    linarith
  have hfinal : Real.exp (-19:ℝ) ≤ 9e-7 := by
    rw [Real.exp_neg, ← one_div]
    rw [div_le_iff₀ (Real.exp_pos (19:ℝ))]
    nlinarith [hexp19]
  exact le_trans hg_le hfinal
