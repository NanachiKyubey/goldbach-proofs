import Mathlib

-- child 1 zh: Dusart（2018，Ramanujan J. 45，227–251）定理 5.6 的显式部分：存在常数 B，使 log x ≥ 1500 时 |∑_{p≤x} 1/p − log log x − B| ≤ 1/(5 log³x)（原文对 x ≥ 2278383 成立，B 为 Mertens 常数）。
-- child 1 en: Explicit part of Dusart (2018, Ramanujan J. 45, 227-251), Theorem 5.6: some constant B satisfies |sum_{p<=x} 1/p - log log x - B| <= 1/(5 log^3 x) for log x >= 1500 (stated there for x >= 2278383 with B the Mertens constant).
-- child 2 zh: Mertens（1874）常数恒等式：∑_{p≤x} 1/p − log log x 收敛到 γ + ∑_p (log(1 − 1/p) + 1/p)（Hardy–Wright 定理 427–428）。
-- child 2 en: Mertens (1874) constant identity: sum_{p<=x} 1/p - log log x tends to gamma + sum_p (log(1 - 1/p) + 1/p) (Hardy-Wright, Theorems 427-428).
-- Child 1 forces the limit to be B, so B equals the Mertens constant; the endpoint loss from the ceiling cutoff is at most 1e-10.

theorem Conjectures.Cuts.Cut6762717280322a17273cc8b8
    (hDusart : ∃ B : ℝ, ∀ x : ℝ, (1500 : ℝ) ≤ Real.log x →
      |(∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x) - B| ≤ 1 / (5 * Real.log x ^ 3))
    (hMertens : Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)) Filter.atTop
      (nhds (Real.eulerMascheroniConstant + ∑' (p : Nat.Primes),
        (Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ))))) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (1500 : ℝ) ≤ Real.log x2 → Real.log x2 ≤ (3000 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6) := by
  obtain ⟨B, hB⟩ := hDusart
  -- the explicit bound pins the limit, so B is the Mertens constant
  have hg : Filter.Tendsto (fun x : ℝ => 1 / (5 * Real.log x ^ 3)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => 5 * Real.log x ^ 3) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop)
    exact Filter.Tendsto.congr (fun x => by simp only [Pi.inv_apply, one_div]) h1.inv_tendsto_atTop
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      ‖((∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x)) - B‖ ≤ 1 / (5 * Real.log x ^ 3) := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1500)] with x hx
    have hL : (1500 : ℝ) ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1500) hx
      rwa [Real.log_exp] at this
    rw [Real.norm_eq_abs]
    exact hB x hL
  have hTB : Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)) Filter.atTop (nhds B) :=
    tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hev hg)
  have hBM := tendsto_nhds_unique hTB hMertens
  dsimp only
  intro x hx hL hL2
  rw [← hBM]
  have hLpos : 0 < Real.log x := by linarith
  have hxpos : 0 < x := lt_trans (Real.exp_pos 100) hx
  -- x is huge
  have hxbig : (1e11 : ℝ) ≤ x := by
    have h1 := Real.pow_div_factorial_le_exp (x := Real.log x) (hx := le_of_lt hLpos) (n := 4)
    rw [Real.exp_log hxpos] at h1
    have h2 : (1500 : ℝ) ^ 4 ≤ Real.log x ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
    have h3 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h3] at h1
    nlinarith
  set n := ⌊x⌋₊ with hn
  have hnbig : (1e10 : ℝ) ≤ (n : ℝ) := by
    have := Nat.sub_one_lt_floor x
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  -- compare the floor sum with the ceiling sum
  have hsplit : (∑ p ∈ Finset.range (n + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ Finset.range n with Nat.Prime p, (1 : ℝ) / (p : ℝ)) +
        (if Nat.Prime n then (1 : ℝ) / (n : ℝ) else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
  have hsub : (∑ p ∈ Finset.range n with Nat.Prime p, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨lt_of_lt_of_le hp.1 (Nat.floor_le_ceil x), hp.2⟩
    · intro p _ _
      positivity
  have hite : (if Nat.Prime n then (1 : ℝ) / (n : ℝ) else 0) ≤ 1e-10 := by
    have hinv : (1 : ℝ) / (n : ℝ) ≤ 1e-10 := by
      rw [div_le_iff₀ hnpos]
      linarith
    split_ifs
    · exact hinv
    · norm_num
  have hlow := (abs_le.mp (hB x hL)).1
  have herr : 1 / (5 * Real.log x ^ 3) + 1e-10 ≤ 2964e-9 / Real.log x := by
    have hcube : 1 / (5 * Real.log x ^ 3) ≤ 1e-7 / Real.log x := by
      rw [div_le_div_iff₀ (by positivity) hLpos]
      nlinarith [mul_pos hLpos hLpos]
    have hsmall : (1e-10 : ℝ) ≤ 1e-6 / Real.log x := by
      rw [le_div_iff₀ hLpos]
      nlinarith
    have hsum : 1e-7 / Real.log x + 1e-6 / Real.log x ≤ 2964e-9 / Real.log x := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
    linarith
  linarith
