import Mathlib

theorem Conjectures.Cuts.Task4408fc5d5e2282c736cf83f3 : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ),   (1 / 4 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         Nat.Prime x5 →           have x7 : ℕ := x5 ^ (2 : ℕ);           x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 → ∀ (x11 : ℕ), x7 * x5 < x11 → x11 ≤ x7 ^ (2 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  classical
  intro x1 x2 hx2
  have h4 : (0 : ℝ) < 4 * x2 - 1 := by linarith
  have hlit := (isLittleO_log_rpow_atTop h4).def (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [Filter.eventually_atTop] at hlit
  obtain ⟨Q, hQ⟩ := hlit
  refine ⟨⌈Q⌉₊ ^ 4, ?_⟩
  intro q hq x7 hN x9 hcop m hgt hle
  have hq2 : 2 ≤ q := hq.two_le
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have h2' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hx7 : (x7 : ℝ) = (q : ℝ) ^ 2 := by simp [x7]
  have hqpow : ⌈Q⌉₊ ^ 4 ≤ q ^ 4 := by
    have h : x7 ^ 2 = q ^ 4 := by
      rw [show x7 = q ^ 2 by simp [x7]]
      ring
    rw [h] at hN
    exact hN
  have hq0q : ⌈Q⌉₊ ≤ q := (Nat.pow_le_pow_iff_left (by norm_num : (4 : ℕ) ≠ 0)).mp hqpow
  have hQq : Q ≤ (q : ℝ) := by
    have h1 : Q ≤ (⌈Q⌉₊ : ℝ) := Nat.le_ceil Q
    have h2 : (⌈Q⌉₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0q
    linarith
  have hlogq : Real.log (q : ℝ) ≤ (1 / 4) * (q : ℝ) ^ (4 * x2 - 1) := by
    have h := hQ (q : ℝ) hQq
    have hlog_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    have hrpow_nonneg : 0 ≤ (q : ℝ) ^ (4 * x2 - 1) := Real.rpow_nonneg (le_of_lt hqpos) _
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog_nonneg, abs_of_nonneg hrpow_nonneg] using h
  have hx7ge1 : 1 ≤ x7 := by
    rw [show x7 = q ^ 2 by simp [x7]]
    exact Nat.succ_le_of_lt (pow_pos (by omega : 0 < q) 2)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have hm1n : 1 ≤ m := by omega
    exact_mod_cast hm1n
  have hterm : ∀ k ∈ Finset.range m, ‖(↑(ArithmeticFunction.vonMangoldt k) : ℂ) * Complex.exp (↑((2 : ℝ) * Real.pi * (k : ℝ) * (↑x9 / ↑x7)) * Complex.I)‖ = (ArithmeticFunction.vonMangoldt k) := by
    intro k hk
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm : ‖x1 m (↑x9 / ↑x7)‖ ≤ (m : ℝ) * Real.log (m : ℝ) := by
    calc ‖x1 m (↑x9 / ↑x7)‖
        ≤ ∑ k ∈ Finset.range m, ‖(↑(ArithmeticFunction.vonMangoldt k) : ℂ) * Complex.exp (↑((2 : ℝ) * Real.pi * (k : ℝ) * (↑x9 / ↑x7)) * Complex.I)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range m, (ArithmeticFunction.vonMangoldt k) := Finset.sum_congr rfl hterm
    _ ≤ ∑ k ∈ Finset.range m, Real.log (m : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hklt : k < m := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0
          rw [ArithmeticFunction.vonMangoldt_apply]
          simp
          exact Real.log_nonneg hm1
        · have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
          have hlogk : Real.log (k : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hk1 (by exact_mod_cast (le_of_lt hklt))
          exact le_trans ArithmeticFunction.vonMangoldt_le_log hlogk
    _ = (m : ℝ) * Real.log (m : ℝ) := by simp
  have hmq : (m : ℝ) ≤ (q : ℝ) ^ 4 := by
    have h2 : x7 ^ 2 = q ^ 4 := by
      rw [show x7 = q ^ 2 by simp [x7]]
      ring
    have h3 : ((x7 ^ 2 : ℕ) : ℝ) = (q : ℝ) ^ 4 := by rw [h2, Nat.cast_pow]
    rw [← h3]
    exact_mod_cast hle
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have hx7pos : 0 < x7 := by
      rw [show x7 = q ^ 2 by simp [x7]]
      exact pow_pos (by omega : 0 < q) 2
    have hx7m : x7 < m := by
      have h1 : x7 * 1 ≤ x7 * q := Nat.mul_le_mul_left x7 (by omega : 1 ≤ q)
      have h2 : x7 ≤ x7 * q := by simpa using h1
      exact lt_of_le_of_lt h2 hgt
    have h0m : 0 < m := lt_of_le_of_lt (Nat.zero_le x7) hx7m
    exact_mod_cast h0m
  have hlogm4 : Real.log (m : ℝ) ≤ 4 * Real.log (q : ℝ) := by
    calc Real.log (m : ℝ) ≤ Real.log ((q : ℝ) ^ 4) := Real.log_le_log hm0 hmq
    _ = 4 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
  have hnonneg : 0 ≤ (q : ℝ) ^ (4 * x2 - 1) := Real.rpow_nonneg (le_of_lt hqpos) _
  have h3 : 4 * Real.log (q : ℝ) ≤ (q : ℝ) ^ (4 * x2 - 1) := by nlinarith [hlogq, hnonneg]
  have hlogm_ub : Real.log (m : ℝ) ≤ (q : ℝ) ^ (4 * x2 - 1) := le_trans hlogm4 h3
  have hmlogm : (m : ℝ) * Real.log (m : ℝ) ≤ (q : ℝ) ^ 4 * (q : ℝ) ^ (4 * x2 - 1) := by
    apply mul_le_mul hmq hlogm_ub (Real.log_nonneg hm1) (by positivity)
  have hstep : (q : ℝ) ^ 4 * (q : ℝ) ^ (4 * x2 - 1) = (q : ℝ) ^ (3 + 4 * x2) := by
    have h4' : ((q : ℝ) ^ 4) = (q : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast (q : ℝ) 4).symm
    rw [h4', ← Real.rpow_add hqpos]
    congr 1
    ring
  have htarget : ((x7 ^ 2 : ℕ) : ℝ) ^ ((3 / 4 : ℝ) + x2) = (q : ℝ) ^ (3 + 4 * x2) := by
    have hcast : ((x7 ^ 2 : ℕ) : ℝ) = ((q : ℝ) ^ 2) ^ 2 := by rw [Nat.cast_pow, hx7]
    rw [hcast, show ((q : ℝ) ^ 2) ^ 2 = (q : ℝ) ^ 4 by ring]
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_of_lt hqpos
    calc ((q : ℝ) ^ 4) ^ ((3 / 4 : ℝ) + x2)
        = (q : ℝ) ^ ((4 : ℝ) * ((3 / 4 : ℝ) + x2)) := by
            have h1 : ((q : ℝ) ^ 4) = (q : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast (q : ℝ) 4).symm
            rw [h1, ← Real.rpow_mul hq0]
    _ = (q : ℝ) ^ (3 + 4 * x2) := by
            congr 1
            ring
  calc ‖x1 m (↑x9 / ↑x7)‖ ≤ (m : ℝ) * Real.log (m : ℝ) := hnorm
    _ ≤ (q : ℝ) ^ 4 * (q : ℝ) ^ (4 * x2 - 1) := hmlogm
    _ = (q : ℝ) ^ (3 + 4 * x2) := hstep
    _ = ((x7 ^ 2 : ℕ) : ℝ) ^ ((3 / 4 : ℝ) + x2) := htarget.symm
