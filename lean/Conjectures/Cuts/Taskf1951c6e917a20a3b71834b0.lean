import Mathlib

open Filter Finset

theorem Conjectures.Cuts.Taskf1951c6e917a20a3b71834b0 : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 → x4 ≤ (x5 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ (x8 : ℝ), ∀ x9 ≤ x5 ^ (3 : ℕ), ‖x1 x9 x8‖ ≤ ↑((x5 ^ (2 : ℕ)) ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  intro S ε hε
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ ε := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hε).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
    simpa only [Real.rpow_one, one_mul, Real.norm_of_nonneg (Real.log_nonneg hx₁),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) ε)] using hx
  obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hlog)
  refine ⟨T, ?_⟩
  intro p hp hpT θ m hm
  let N : ℕ := (p ^ 2) ^ 2
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hNpos : 0 < N := pow_pos (pow_pos hp.pos _) _
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hNpos)
  have hN_power : (N : ℝ) = (p : ℝ) ^ 4 := by simp [N, Nat.cast_pow, ← pow_mul]
  have hpow : (N : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) ^ 3 := by
    rw [hN_power, ← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul hp₀.le]
    rw [show (↑(4 : ℕ) : ℝ) * (3 / 4) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpN : p ^ 3 ≤ N := by
    change p ^ 3 ≤ (p ^ 2) ^ 2
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by decide)
  have hterm (j : ℕ) (hj : j ∈ range m) :
      ‖(↑(ArithmeticFunction.vonMangoldt j) : ℂ) *
        Complex.exp (↑((2 : ℝ) * Real.pi * ↑j * θ) * Complex.I)‖ ≤ Real.log (N : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one]
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · simpa using Real.log_nonneg hN₁
    · have hle : j ≤ N := ((mem_range.mp hj).le.trans hm).trans hpN
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hj₀) (by exact_mod_cast hle))
  change ‖S m θ‖ ≤ (N : ℝ) ^ (3 / 4 + ε)
  calc
    _ ≤ ∑ j ∈ range m, Real.log (N : ℝ) := (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ = (m : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ (p : ℝ) ^ 3 * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.log_nonneg hN₁)
    _ ≤ (p : ℝ) ^ 3 * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left (hT N hpT) (by positivity)
    _ = _ := by rw [← hpow, Real.rpow_add hN₀]
