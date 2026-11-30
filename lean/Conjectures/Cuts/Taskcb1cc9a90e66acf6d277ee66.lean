import Mathlib

open Filter

theorem Conjectures.Cuts.Taskcb1cc9a90e66acf6d277ee66 : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         have x6 : ℕ := (2 : ℕ) ^ x4;         ↑((2 : ℕ) * ((x6.sqrt + (1 : ℕ)) * (Nat.log (2 : ℕ) x6 + (1 : ℕ)))) ≤ x1 * ↑x6 / Real.log ↑x6 ^ (2 : ℕ)) := by
  intro b hb
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := b * Real.log 2 / 8
  have hc : 0 < c := by positivity
  have hAsymptotic : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ 3 ≤ c * Real.sqrt x := by
    have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1/2)).bound hc
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx
    have hx' : ‖Real.log x ^ 3‖ ≤ c * Real.sqrt x := by
      simpa only [← Real.sqrt_eq_rpow,
        Real.norm_of_nonneg (Real.sqrt_nonneg x)] using hx
    simpa only [Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx₁) 3)] using hx'
  obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hAsymptotic)
  refine ⟨max T 1, ?_⟩
  intro k hk N
  have hk₁ : 1 ≤ k := (le_max_right _ _).trans hk
  have hkN : k ≤ N := k.lt_two_pow_self.le
  have hN : (1 : ℝ) < N := by
    exact_mod_cast (one_lt_pow₀ (by decide : (1 : ℕ) < 2) (by omega : k ≠ 0))
  let L := Real.log (N : ℝ)
  let S := Real.sqrt (N : ℝ)
  have hL : 0 < L := Real.log_pos hN
  have hS : 1 ≤ S := by dsimp only [S]; exact Real.one_le_sqrt.mpr hN.le
  have hSq : S ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsqrt : (N.sqrt : ℝ) ≤ S := by
    have hnat : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
    nlinarith [Nat.cast_nonneg (α := ℝ) N.sqrt]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hlog : L = (k : ℝ) * Real.log 2 := by
    dsimp only [N, L]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogBudget : (Nat.log 2 N : ℝ) + 1 ≤ 2 * L / Real.log 2 := by
    change (Nat.log 2 (2 ^ k) : ℝ) + 1 ≤ _
    rw [Nat.log_pow (by decide), hlog]
    apply (le_div_iff₀ hlog₂).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hkR) hlog₂.le]
  have hBudget : ((2 * ((N.sqrt + 1) * (Nat.log 2 N + 1)) : ℕ) : ℝ) ≤
      (8 / Real.log 2) * S * L := by
    push_cast
    calc
      _ ≤ 2 * ((2 * S) * (2 * L / Real.log 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (by linarith) hlogBudget (by positivity) (by positivity)
      _ = _ := by ring
  have hSmall : L ^ 3 ≤ c * S := hT N (((le_max_left _ _).trans hk).trans hkN)
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ ((8 / Real.log 2) * S * L) * L ^ 2 :=
      mul_le_mul_of_nonneg_right hBudget (sq_nonneg L)
    _ = ((8 / Real.log 2) * S) * L ^ 3 := by ring
    _ ≤ ((8 / Real.log 2) * S) * (c * S) := by
      apply mul_le_mul_of_nonneg_left hSmall
      positivity
    _ = b * (N : ℝ) := by
      rw [← hSq]
      dsimp [c]
      field_simp [hlog₂.ne']
