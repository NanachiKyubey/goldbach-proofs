import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter

/-- A uniform bound for the integer-division remainder, with threshold depending only on ε. -/
theorem Conjectures.Cuts.Taska9b3f6b28835e0e6be2be0f3 :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 x6 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x6 → x4 < x6 ^ (4 : ℕ) → (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x5 : ℝ) → (↑(x4 / (x6 - (1 : ℕ))) : ℝ) ≤ x1 * (↑x5 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ)) := by
  intro ε hε
  -- The exponent left for the logarithm is exactly 817/1000 - 3/4.
  have hlogEventually := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (show 0 < (67/1000 : ℝ) by norm_num)).bound
      (show 0 < ε / 2 by positivity))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlogEventually
  refine ⟨max T 2, ?_⟩
  intro N H z hN hz hcut hH
  have hNgt : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : 0 < (N : ℝ) := lt_trans zero_lt_one hNgt
  have hlog := hT N (le_trans (le_max_left T 2) hN)
  change ‖Real.log (N : ℝ) ^ (2 : ℝ)‖ ≤ ε / 2 * ‖(N : ℝ) ^ (67/1000 : ℝ)‖ at hlog
  rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hlog

  -- The fourth-root cutoff and z - 1 ≥ z/2 control the natural quotient.
  have hroot : (N : ℝ)^(1/4 : ℝ) ≤ (z : ℝ) := calc
    _ ≤ ((z : ℝ)^4)^(1/4 : ℝ) :=
      Real.rpow_le_rpow hNpos.le (by exact_mod_cast hcut.le) (by norm_num)
    _ = (z : ℝ) := by
      rw [one_div]
      exact Real.pow_rpow_inv_natCast (by positivity) (by decide : (4 : ℕ) ≠ 0)
  have hhalf : (z : ℝ) ≤ 2 * ((z - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : z ≤ 2 * (z - 1))
  have hden : 0 < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z - 1)
  have hquot : ((N / (z - 1) : ℕ) : ℝ) ≤ 2 * (N : ℝ)^(3/4 : ℝ) := by
    apply Nat.cast_div_le.trans
    apply (div_le_iff₀ hden).2
    calc
      (N : ℝ) = (N : ℝ)^(3/4 : ℝ) * (N : ℝ)^(1/4 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ (N : ℝ)^(3/4 : ℝ) * (2 * ((z - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hroot.trans hhalf) (Real.rpow_nonneg hNpos.le _)
      _ = _ := by ring

  apply (le_div_iff₀ (sq_pos_of_pos (Real.log_pos hNgt))).2
  calc
    _ ≤ (2 * (N : ℝ)^(3/4 : ℝ)) * (ε / 2 * (N : ℝ)^(67/1000 : ℝ)) :=
      mul_le_mul hquot hlog (sq_nonneg _) (by positivity)
    _ = ε * ((N : ℝ)^(3/4 : ℝ) * (N : ℝ)^(67/1000 : ℝ)) := by ring
    _ = ε * (N : ℝ)^(817/1000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    _ ≤ ε * (H : ℝ) := mul_le_mul_of_nonneg_left hH hε.le
