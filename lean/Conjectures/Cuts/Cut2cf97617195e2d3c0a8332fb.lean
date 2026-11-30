import Mathlib

-- child 1 zh: Axler 2018（Integers 18，A52，命题 7 左侧不等式，对一切 x > 1 成立）在 k ≥ 10^19 的整数处：素数倒数和至少为 log log k + B − 1/(20 log³k) − 3/(16 log⁴k)。
-- child 1 en: Axler 2018 (Integers 18, paper A52, Proposition 7, left-hand inequality, valid for every x above 1) at integers k from 10^19 on: the reciprocal prime sum up to k is at least log log k + B - 1/(20 log^3 k) - 3/(16 log^4 k).
-- child 2 zh: 剩余窄带：对 e^100 < x 且 log x ≤ 136，证明 2.964e-6/log x 的 Mertens 下界（Axler 的误差项在 log x 约 130 以下大于所需预算）。
-- child 2 en: Residual narrow band: the Mertens lower bound with error 2.964e-6/log x for e^100 < x and log x at most 136, where the Axler error term exceeds the required budget.

theorem Conjectures.Cuts.Cut2cf97617195e2d3c0a8332fb
    (hAxler : have B : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ));
      ∀ k : ℕ, (10 : ℕ) ^ (19 : ℕ) ≤ k →
        Real.log (Real.log (k : ℝ)) + B - 1 / (20 * Real.log (k : ℝ) ^ 3) - 3 / (16 * Real.log (k : ℝ) ^ 4) ≤
          ∑ p ∈ Finset.range (k + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ))
    (hBand : have B : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ));
      ∀ x : ℝ, Real.exp 100 < x → Real.log x ≤ 136 →
        Real.log (Real.log x) + B - 2964e-9 / Real.log x ≤
          ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (1500 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5) := by
  dsimp only at hAxler hBand ⊢
  intro x hx _hx1500
  by_cases hlog : Real.log x ≤ 136
  · exact hBand x hx hlog
  · have hlog' : 136 < Real.log x := lt_of_not_ge hlog
    have hx0 : (0 : ℝ) < x := lt_trans (Real.exp_pos 100) hx
    -- 10^19 = exp (19 log 10) and 19 log 10 < 76 log 2 < 136 < log x
    have hx19 : (10 : ℝ) ^ (19 : ℕ) < x := by
      have h10 : Real.log 10 < 4 * Real.log 2 := by
        have h16 : Real.log 10 < Real.log 16 := Real.log_lt_log (by norm_num) (by norm_num)
        have h16' : Real.log (16 : ℝ) = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      have hl2 := Real.log_two_lt_d9
      have hlt : Real.log ((10 : ℝ) ^ (19 : ℕ)) < Real.log x := by
        rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_lt_log_iff (by positivity) hx0).mp hlt
    have hc : (10 : ℕ) ^ (19 : ℕ) < ⌈x⌉₊ := by
      rw [Nat.lt_ceil]; exact_mod_cast hx19
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k + 1 = ⌈x⌉₊ := ⟨⌈x⌉₊ - 1, by omega⟩
    have hk19 : (10 : ℕ) ^ (19 : ℕ) ≤ k := by omega
    have hA := hAxler k hk19
    rw [hk] at hA
    have hkR : (k : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by exact_mod_cast hk
    have hkx : (k : ℝ) < x := by
      have := Nat.ceil_lt_add_one hx0.le; linarith
    have hxk : x ≤ (k : ℝ) + 1 := by
      have := Nat.le_ceil x; linarith
    have hk19R : (10 : ℝ) ^ (19 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hk19
    have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk19R
    set Lx := Real.log x with hLx
    set Lk := Real.log (k : ℝ) with hLk
    have hd0 : Lk ≤ Lx := Real.log_le_log hkpos hkx.le
    have hd1 : Lx - Lk ≤ 1 / (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hx0 hkpos)
      rw [Real.log_div hx0.ne' hkpos.ne'] at h
      have h2 : x / k - 1 ≤ 1 / k := by
        rw [div_sub_one hkpos.ne', div_le_div_iff_of_pos_right hkpos]; linarith
      linarith
    have hinv : 1 / (k : ℝ) ≤ 1 / (10 : ℝ) ^ (19 : ℕ) :=
      one_div_le_one_div_of_le (by positivity) hk19R
    have hd : Lx - Lk ≤ 1e-19 := by
      have : (1 : ℝ) / (10 : ℝ) ^ (19 : ℕ) = 1e-19 := by norm_num
      linarith
    have ht : (135 : ℝ) ≤ Lk := by linarith
    have htpos : 0 < Lk := by linarith
    have hLxpos : 0 < Lx := by linarith
    have hll : Real.log Lx - Real.log Lk ≤ (Lx - Lk) / Lk := by
      have h := Real.log_le_sub_one_of_pos (div_pos hLxpos htpos)
      rw [Real.log_div hLxpos.ne' htpos.ne'] at h
      have h2 : Lx / Lk - 1 = (Lx - Lk) / Lk := by field_simp
      linarith
    have ha : (Lx - Lk) / Lk ≤ 1e-19 / Lk := div_le_div_of_nonneg_right hd htpos.le
    have hb : 1 / (20 * Lk ^ 3) ≤ 1 / (364500 * Lk) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (18225 : ℝ) ≤ Lk ^ 2 := by nlinarith
      nlinarith
    have hc3 : 3 / (16 * Lk ^ 4) ≤ 3 / (39366000 * Lk) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have h2 : (18225 : ℝ) ≤ Lk ^ 2 := by nlinarith
      have h3 : (2460375 : ℝ) ≤ Lk ^ 3 := by nlinarith
      nlinarith
    have hsum : 1e-19 / Lk + 1 / (364500 * Lk) + 3 / (39366000 * Lk) =
        (1e-19 + 1 / 364500 + 3 / 39366000) / Lk := by
      field_simp
    have hfin : (1e-19 + 1 / 364500 + 3 / 39366000) / Lk ≤ 2964e-9 / Lx := by
      rw [div_le_div_iff₀ htpos hLxpos]
      nlinarith
    have key : (Lx - Lk) / Lk + 1 / (20 * Lk ^ 3) + 3 / (16 * Lk ^ 4) ≤ 2964e-9 / Lx := by
      linarith
    linarith
