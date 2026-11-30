import Mathlib

-- child 1 zh: Axler 2018（Integers 18，A52，命题 7）的显式部分：存在常数 B，使对一切 x ≥ 46909074 有 |∑_{p≤x} 1/p − log log x − B| ≤ 1/(20 log³x) + 3/(16 log⁴x)（原文左侧不等式对 x > 1 成立，右侧对 x ≥ 46909074 成立，B 为 (5.2) 定义的 Mertens 常数）。
-- child 1 en: Explicit part of Axler 2018 (Integers 18, paper A52, Proposition 7): some constant B satisfies |sum_{p<=x} 1/p - log log x - B| <= 1/(20 log^3 x) + 3/(16 log^4 x) for every x >= 46909074 (the paper proves the left inequality for x > 1 and the right one for x >= 46909074, with B the Mertens constant of its equation (5.2)).
-- child 2 zh: Mertens（1874）常数恒等式：∑_{p≤x} 1/p − log log x 收敛到 γ + ∑_p (log(1 − 1/p) + 1/p)（Hardy–Wright 定理 427–428）。
-- child 2 en: Mertens (1874) constant identity: sum_{p<=x} 1/p - log log x tends to gamma + sum_p (log(1 - 1/p) + 1/p) (Hardy-Wright, Theorems 427-428).
-- Child 1 forces the limit to be B, so B is the Mertens constant. For log x > 100 the Axler error
-- 1/(20 log^3 x) + 3/(16 log^4 x) is at most 5.2e-6/log x, inside the target 6.836e-6/log x,
-- and the ceiling cutoff of the parent only drops terms from the sum up to x.

theorem Conjectures.Cuts.Cut0006359b9359c1daf33b4825
    (hAxler : ∃ B : ℝ, ∀ x : ℝ, (46909074 : ℝ) ≤ x →
      |(∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x) - B| ≤
        1 / (20 * Real.log x ^ 3) + 3 / (16 * Real.log x ^ 4))
    (hMertens : Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)) Filter.atTop
      (nhds (Real.eulerMascheroniConstant + ∑' (p : Nat.Primes),
        (Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ))))) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (3000 : ℝ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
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
  dsimp only
  intro x hx _hL
  rw [← hBM]
  have hxpos : 0 < x := lt_trans (Real.exp_pos 100) hx
  have hL : (100 : ℝ) < Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos 100) hx
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log x := by linarith
  -- x is far above the Axler threshold
  have hbig : (46909074 : ℝ) ≤ x := by
    have h1 := Real.pow_div_factorial_le_exp (x := (100 : ℝ)) (by norm_num) 5
    have h3 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [h3] at h1
    have h4 : (46909074 : ℝ) ≤ (100 : ℝ) ^ 5 / 120 := by norm_num
    linarith
  have hup := (abs_le.mp (hB x hbig)).2
  -- the ceiling cutoff only drops terms
  have hsub : (∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨lt_of_lt_of_le hp.1 (Nat.ceil_le_floor_add_one x), hp.2⟩
    · intro p _ _
      positivity
  -- the Axler error fits inside the target
  have hL2 : (10000 : ℝ) ≤ Real.log x ^ 2 := by nlinarith
  have hL3 : (1000000 : ℝ) ≤ Real.log x ^ 3 := by nlinarith
  have e1 : 1 / (20 * Real.log x ^ 3) ≤ 5e-6 / Real.log x := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    nlinarith [mul_le_mul_of_nonneg_left hL2 hLpos.le]
  have e2 : 3 / (16 * Real.log x ^ 4) ≤ 2e-7 / Real.log x := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    nlinarith [mul_le_mul_of_nonneg_left hL3 hLpos.le]
  have e3 : 5e-6 / Real.log x + 2e-7 / Real.log x ≤ 6836e-9 / Real.log x := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
  linarith
