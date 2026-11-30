import Mathlib

-- child 1 zh: Axler 2018（Integers 18，A52，命题 7）的显式部分：存在常数 B，使对一切 x ≥ 46909074 有 |∑_{p≤x} 1/p − log log x − B| ≤ 1/(20 log³x) + 3/(16 log⁴x)（原文左侧不等式对 x > 1 成立，右侧对 x ≥ 46909074 成立，B 为 (5.2) 定义的 Mertens 常数）。
-- child 1 en: Explicit part of Axler 2018 (Integers 18, paper A52, Proposition 7): some constant B satisfies |sum_{p<=x} 1/p - log log x - B| <= 1/(20 log^3 x) + 3/(16 log^4 x) for every x >= 46909074 (the paper proves the left inequality for x > 1 and the right one for x >= 46909074, with B the Mertens constant of its equation (5.2)).
-- child 2 zh: Mertens（1874）常数恒等式：∑_{p≤x} 1/p − log log x 收敛到 γ + ∑_p (log(1 − 1/p) + 1/p)（Hardy–Wright 定理 427–428）。
-- child 2 en: Mertens (1874) constant identity: sum_{p<=x} 1/p - log log x tends to gamma + sum_p (log(1 - 1/p) + 1/p) (Hardy-Wright, Theorems 427-428).
-- child 3 zh: 剩余有限对数段：对 10^12 < x 且 log x ≤ 136，证明 −2.964e-6/log x 与 6.836e-6/log x 的双侧界（Axler 的误差在此段比目标大，需 Büthe 2018 的 θ 表与 BKLNW 2021 表 8 经 Rosser–Schoenfeld 恒等式积分）。
-- child 3 en: Residual band: the two-sided bounds -2.964e-6/log x and 6.836e-6/log x for 10^12 < x with log x at most 136, where the Axler error is larger than the target (to be integrated from the theta bounds of Buthe 2018 and BKLNW 2021 Table 8 through the Rosser-Schoenfeld identity).
-- Child 1 forces the limit to be B, so B is the Mertens constant. For log x > 136 the Axler error is
-- at most 2.85e-6/log x, inside both targets, and the ceiling cutoff loses at most 1/floor(x) on the
-- lower side, which is below 1e-7/log x there.

theorem Conjectures.Cuts.Cut1d8c57ce94709ad01da313ba
    (hAxler : ∃ B : ℝ, ∀ x : ℝ, (46909074 : ℝ) ≤ x →
      |(∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x) - B| ≤
        1 / (20 * Real.log x ^ 3) + 3 / (16 * Real.log x ^ 4))
    (hMertens : Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)) Filter.atTop
      (nhds (Real.eulerMascheroniConstant + ∑' (p : Nat.Primes),
        (Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ)))))
    (hBand : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → Real.log x2 ≤ (136 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ∧ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ∧ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  obtain ⟨B, hB⟩ := hAxler
  -- the explicit bound pins the limit, so B is the Mertens constant
  have t1 : Filter.Tendsto (fun x : ℝ => (20 * Real.log x ^ 3)⁻¹) Filter.atTop (nhds 0) :=
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 20)
      ((Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
        Real.tendsto_log_atTop)).inv_tendsto_atTop
  have t2 : Filter.Tendsto (fun x : ℝ => (16 * Real.log x ^ 4)⁻¹) Filter.atTop (nhds 0) :=
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 16)
      ((Filter.tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
        Real.tendsto_log_atTop)).inv_tendsto_atTop
  have hg : Filter.Tendsto
      (fun x : ℝ => 1 / (20 * Real.log x ^ 3) + 3 / (16 * Real.log x ^ 4))
      Filter.atTop (nhds 0) := by
    have h := t1.add (t2.const_mul 3)
    rw [mul_zero, add_zero] at h
    refine h.congr (fun x => ?_)
    simp only [div_eq_mul_inv, one_mul]
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      ‖((∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x)) - B‖ ≤
        1 / (20 * Real.log x ^ 3) + 3 / (16 * Real.log x ^ 4) := by
    filter_upwards [Filter.eventually_ge_atTop (46909074 : ℝ)] with x hx
    rw [Real.norm_eq_abs]
    exact hB x hx
  have hTB : Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)) Filter.atTop (nhds B) :=
    tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hev hg)
  have hBM := tendsto_nhds_unique hTB hMertens
  dsimp only at hBand ⊢
  intro x hx
  by_cases hlog : Real.log x ≤ 136
  · exact hBand x hx hlog
  rw [← hBM]
  have hL : (136 : ℝ) < Real.log x := lt_of_not_ge hlog
  have hLpos : 0 < Real.log x := by linarith
  have hx12 : (1e12 : ℝ) < x := by
    have h : (10 : ℝ) ^ (12 : ℕ) = 1e12 := by norm_num
    linarith
  have hxpos : 0 < x := by linarith
  have hbig46 : (46909074 : ℝ) ≤ x := by linarith
  -- in this branch x exceeds exp 136, hence 5e14
  have hxhuge : (5e14 : ℝ) ≤ x := by
    have h1 := Real.pow_div_factorial_le_exp (x := (136 : ℝ)) (by norm_num) 10
    have h3 : ((Nat.factorial 10 : ℕ) : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [h3] at h1
    have h4 : (5e14 : ℝ) ≤ (136 : ℝ) ^ 10 / 3628800 := by norm_num
    have h5 : Real.exp 136 < x := by
      have := Real.exp_lt_exp.mpr hL
      rwa [Real.exp_log hxpos] at this
    linarith
  have hA := abs_le.mp (hB x hbig46)
  -- the Axler error fits inside both targets
  have hL2 : (18496 : ℝ) ≤ Real.log x ^ 2 := by nlinarith
  have hL3 : (2515456 : ℝ) ≤ Real.log x ^ 3 := by nlinarith
  have e1 : 1 / (20 * Real.log x ^ 3) ≤ 2.75e-6 / Real.log x := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    nlinarith [mul_le_mul_of_nonneg_left hL2 hLpos.le]
  have e2 : 3 / (16 * Real.log x ^ 4) ≤ 1e-7 / Real.log x := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    nlinarith [mul_le_mul_of_nonneg_left hL3 hLpos.le]
  set n := ⌊x⌋₊ with hn
  have hnx : (x - 1 : ℝ) < (n : ℝ) := Nat.sub_one_lt_floor x
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  -- log x is tiny compared with floor x
  have hlogsmall : Real.log x ≤ 1e-7 * (n : ℝ) := by
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
    have hls : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hxpos.le
    have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hle := Real.log_le_sub_one_of_pos hspos
    rw [hls] at hle
    have hsbig : (2e7 : ℝ) ≤ Real.sqrt x := by nlinarith
    nlinarith
  have hite : (if Nat.Prime n then (1 : ℝ) / (n : ℝ) else 0) ≤ 1e-7 / Real.log x := by
    have hinv : (1 : ℝ) / (n : ℝ) ≤ 1e-7 / Real.log x := by
      rw [div_le_div_iff₀ hnpos hLpos]
      linarith
    split_ifs
    · exact hinv
    · positivity
  have hsplit : (∑ p ∈ Finset.range (n + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ Finset.range n with Nat.Prime p, (1 : ℝ) / (p : ℝ)) +
        (if Nat.Prime n then (1 : ℝ) / (n : ℝ) else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
  have hlowsub : (∑ p ∈ Finset.range n with Nat.Prime p, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨lt_of_lt_of_le hp.1 (Nat.floor_le_ceil x), hp.2⟩
    · intro p _ _
      positivity
  have hupsub : (∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ Finset.range (n + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨lt_of_lt_of_le hp.1 (Nat.ceil_le_floor_add_one x), hp.2⟩
    · intro p _ _
      positivity
  have elo : 2.75e-6 / Real.log x + 1e-7 / Real.log x + 1e-7 / Real.log x ≤
      2964e-9 / Real.log x := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
  have ehi : 2.75e-6 / Real.log x + 1e-7 / Real.log x ≤ 6836e-9 / Real.log x := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
  constructor
  · linarith [hA.1]
  · linarith [hA.2]
