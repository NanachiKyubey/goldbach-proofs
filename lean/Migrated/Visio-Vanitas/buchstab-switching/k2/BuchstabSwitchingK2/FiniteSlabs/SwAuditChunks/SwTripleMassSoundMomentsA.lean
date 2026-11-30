import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundArith
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundThetaSound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Analytic Prime-Power Moments, Kept/Removal Envelopes & Block-Boundary Monotonicity (`SwTripleMassSoundMoments.lean`)

Layer 2 of the `SwTripleMassCore` soundness bridge:
1. Concrete `exp`/`log` bounds (via `expPosLo18_tm_sound`/`expPosHi18_tm_sound`) and elementary `r * exp(-c r)` decay.
2. Unified `swChebS` Chebyshev error bound `|swChebS t - t| ≤ (199/5000) √t (log t)²` on `[2980, ∞)`
   combining `SwQrSoundThetaSound` (`[2980, 178683908]`) + `ψ - θ ≤ (5/2) √x` on `[10^6, ∞)` + GRH Schoenfeld (`[e^19, ∞)`).
3. Tight upper (`1 ≤ k ≤ 12`) and lower (`1 ≤ k ≤ 6`) bounds for `normPrimePowerReal k r` (`r ≥ 8`),
   simultaneously proving both the general `2 * exp(-(k+1)(r-8))` bound and the `k = 1` `8000000 * exp(-2r)` linear bound.
4. Tight upper accuracy `expNegHi18_le_exp_add` for `swExpPosLo20`, plus soundness of `mulExpNegHi22`,
   `normPrimePowerNat18`, `normPrimePowerBounds18`, `betaMomentUpper18 (terms=0)`, `primeMomentCeiling22`,
   `primeMomentFloor18`, and `betaPrefixLower18 (terms=4)`.
5. `quadRatCoeffs` / `quadCeQ` / `quadC2Hi18` / `keptBoundNat18` soundness, all 4 branches of
   `quad_rem_eff_lower`, and block-boundary monotonicity (`rem_quad_block_boundary_mono`,
   `rem_lin_block_boundary_mono`) across `blk0 ∪ blk1`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

noncomputable section

/-! ## Section 1: Concrete Transcendental Bounds & Exponential Decay -/

private lemma exp_ge_of_lo18 (num den : ℕ) (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30)
    (c : ℝ) (hc : c ≤ (expPosLo18 num den : ℝ) / (SW18 : ℝ)) :
    c ≤ Real.exp ((num : ℝ) / (den : ℝ)) :=
  hc.trans (expPosLo18_tm_sound hden hsmall).2

private lemma exp_le_of_hi18 (num den : ℕ) (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30)
    (c : ℝ) (hc : (expPosHi18 num den : ℝ) / (SW18 : ℝ) ≤ c) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ c :=
  (expPosHi18_tm_sound hden hsmall).2.trans hc

theorem exp_8_bounds : (298095 / 100 : ℝ) ≤ Real.exp 8 ∧ Real.exp 8 ≤ (298096 / 100 : ℝ) := by
  constructor
  · have h := exp_ge_of_lo18 8 1 (by decide) (by decide) (298095 / 100 : ℝ) (by
      have hv : (298095 : ℤ) * SW18 ≤ expPosLo18 8 1 * 100 := by decide +kernel
      have hvR : (298095 : ℝ) * (SW18 : ℝ) ≤ (expPosLo18 8 1 : ℝ) * 100 := by exact_mod_cast hv
      rw [div_le_div_iff₀ (by norm_num) SW18_real_pos]; linarith)
    simpa using h
  · have h := exp_le_of_hi18 8 1 (by decide) (by decide) (298096 / 100 : ℝ) (by
      have hv : expPosHi18 8 1 * 100 ≤ 298096 * SW18 := by decide +kernel
      have hvR : (expPosHi18 8 1 : ℝ) * 100 ≤ 298096 * (SW18 : ℝ) := by exact_mod_cast hv
      rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith)
    simpa using h

theorem exp_19_bounds : (178482300 : ℝ) ≤ Real.exp 19 ∧ Real.exp 19 ≤ (178482301 : ℝ) := by
  constructor
  · have h := exp_ge_of_lo18 19 1 (by decide) (by decide) (178482300 : ℝ) (by
      have hv : 178482300 * SW18 ≤ expPosLo18 19 1 := by decide +kernel
      rw [le_div_iff₀ SW18_real_pos]; exact_mod_cast hv)
    simpa using h
  · have h := exp_le_of_hi18 19 1 (by decide) (by decide) (178482301 : ℝ) (by
      have hv : expPosHi18 19 1 ≤ 178482301 * SW18 := by decide +kernel
      rw [div_le_iff₀ SW18_real_pos]; exact_mod_cast hv)
    simpa using h

theorem exp_19_le_mid : Real.exp 19 ≤ (178683908 : ℝ) := by
  linarith [exp_19_bounds.2]

theorem log_2_bounds : (6931 / 10000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (6932 / 10000 : ℝ) := by
  have hlo := LOG2_LO22_sound
  have hhi := LOG2_HI22_sound
  constructor
  · have hv : (6931 : ℤ) * SW_PREC ≤ LOG2_LO22 * 10000 := by decide +kernel
    have hvR : (6931 : ℝ) * (SW_PREC : ℝ) ≤ (LOG2_LO22 : ℝ) * 10000 := by exact_mod_cast hv
    have hsp : (0 : ℝ) < (SW_PREC : ℝ) := by exact_mod_cast SW_PREC_pos
    have h1 : (6931 / 10000 : ℝ) ≤ (LOG2_LO22 : ℝ) / (SW_PREC : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hsp]; linarith
    exact h1.trans hlo
  · have hv : LOG2_HI22 * 10000 ≤ (6932 : ℤ) * SW_PREC := by decide +kernel
    have hvR : (LOG2_HI22 : ℝ) * 10000 ≤ (6932 : ℝ) * (SW_PREC : ℝ) := by exact_mod_cast hv
    have hsp : (0 : ℝ) < (SW_PREC : ℝ) := by exact_mod_cast SW_PREC_pos
    have h1 : (LOG2_HI22 : ℝ) / (SW_PREC : ℝ) ≤ (6932 / 10000 : ℝ) := by
      rw [div_le_div_iff₀ hsp (by norm_num)]; linarith
    exact hhi.trans h1

theorem log_4_le : Real.log 4 ≤ (13864 / 10000 : ℝ) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  linarith [log_2_bounds.2]

theorem exp_3p45_ge : (315 / 10 : ℝ) ≤ Real.exp (345 / 100 : ℝ) := by
  have h := exp_ge_of_lo18 345 100 (by decide) (by decide) (315 / 10 : ℝ) (by
    have hv : (315 : ℤ) * SW18 ≤ expPosLo18 345 100 * 10 := by decide +kernel
    have hvR : (315 : ℝ) * (SW18 : ℝ) ≤ (expPosLo18 345 100 : ℝ) * 10 := by exact_mod_cast hv
    rw [div_le_div_iff₀ (by norm_num) SW18_real_pos]; linarith)
  simpa using h

theorem log_1e6_ge : (138 / 10 : ℝ) ≤ Real.log (1000000 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := exp_le_of_hi18 138 10 (by decide) (by decide) (1000000 : ℝ) (by
    have hv : expPosHi18 138 10 ≤ 1000000 * SW18 := by decide +kernel
    rw [div_le_iff₀ SW18_real_pos]; exact_mod_cast hv)
  simpa using h

theorem exp_neg_half_19_le : Real.exp (-(19 / 2 : ℝ)) ≤ (75 / 1000000 : ℝ) := by
  have h := expNegHi18_sound 19 (den := 2) (by decide +kernel)
  have hv : expNegHi18 19 2 * 1000000 ≤ 75 * SW18 := by decide +kernel
  have hvR : (expNegHi18 19 2 : ℝ) * 1000000 ≤ 75 * (SW18 : ℝ) := by exact_mod_cast hv
  have h1 : (expNegHi18 19 2 : ℝ) / (SW18 : ℝ) ≤ 75 / 1000000 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith
  exact (by simpa using h : Real.exp (-(19 / 2 : ℝ)) ≤ _).trans h1

theorem exp_neg_quarter_19_le : Real.exp (-(19 / 4 : ℝ)) ≤ (87 / 10000 : ℝ) := by
  have h := expNegHi18_sound 19 (den := 4) (by decide +kernel)
  have hv : expNegHi18 19 4 * 10000 ≤ 87 * SW18 := by decide +kernel
  have hvR : (expNegHi18 19 4 : ℝ) * 10000 ≤ 87 * (SW18 : ℝ) := by exact_mod_cast hv
  have h1 : (expNegHi18 19 4 : ℝ) / (SW18 : ℝ) ≤ 87 / 10000 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith
  exact (by simpa using h : Real.exp (-(19 / 4 : ℝ)) ≤ _).trans h1

theorem exp_neg_sixth_19_le : Real.exp (-(19 / 6 : ℝ)) ≤ (422 / 10000 : ℝ) := by
  have h := expNegHi18_sound 19 (den := 6) (by decide +kernel)
  have hv : expNegHi18 19 6 * 10000 ≤ 422 * SW18 := by decide +kernel
  have hvR : (expNegHi18 19 6 : ℝ) * 10000 ≤ 422 * (SW18 : ℝ) := by exact_mod_cast hv
  have h1 : (expNegHi18 19 6 : ℝ) / (SW18 : ℝ) ≤ 422 / 10000 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith
  exact (by simpa using h : Real.exp (-(19 / 6 : ℝ)) ≤ _).trans h1

theorem exp_neg_3tenths_19_le : Real.exp (-(57 / 10 : ℝ)) ≤ (34 / 10000 : ℝ) := by
  have h := expNegHi18_sound 57 (den := 10) (by decide +kernel)
  have hv : expNegHi18 57 10 * 10000 ≤ 34 * SW18 := by decide +kernel
  have hvR : (expNegHi18 57 10 : ℝ) * 10000 ≤ 34 * (SW18 : ℝ) := by exact_mod_cast hv
  have h1 : (expNegHi18 57 10 : ℝ) / (SW18 : ℝ) ≤ 34 / 10000 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith
  exact (by simpa using h : Real.exp (-(57 / 10 : ℝ)) ≤ _).trans h1

theorem exp_neg_3halves_le : Real.exp (-(3 / 2 : ℝ)) ≤ (2232 / 10000 : ℝ) := by
  have h := expNegHi18_sound 3 (den := 2) (by decide +kernel)
  have hv : expNegHi18 3 2 * 10000 ≤ 2232 * SW18 := by decide +kernel
  have hvR : (expNegHi18 3 2 : ℝ) * 10000 ≤ 2232 * (SW18 : ℝ) := by exact_mod_cast hv
  have h1 : (expNegHi18 3 2 : ℝ) / (SW18 : ℝ) ≤ 2232 / 10000 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith
  exact (by simpa using h : Real.exp (-(3 / 2 : ℝ)) ≤ _).trans h1

theorem exp_neg_4_le : Real.exp (-4 : ℝ) ≤ (184 / 10000 : ℝ) := by
  have h := expNegHi18_sound 4 (den := 1) (by decide +kernel)
  have hv : expNegHi18 4 1 * 10000 ≤ 184 * SW18 := by decide +kernel
  have hvR : (expNegHi18 4 1 : ℝ) * 10000 ≤ 184 * (SW18 : ℝ) := by exact_mod_cast hv
  have h1 : (expNegHi18 4 1 : ℝ) / (SW18 : ℝ) ≤ 184 / 10000 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith
  exact (by simpa using h : Real.exp (-4 : ℝ) ≤ _).trans h1

/-- Elementary decay: `r * exp(-c * r) ≤ r0 * exp(-c * r0)` whenever `r0 ≤ r`, `0 < c`, `1 ≤ c * r0`. -/
theorem mul_exp_neg_le_of_ge {r r0 c : ℝ} (hc : 0 < c) (hcr : 1 ≤ c * r0) (hr : r0 ≤ r) :
    r * Real.exp (-(c * r)) ≤ r0 * Real.exp (-(c * r0)) := by
  set t := r - r0
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hexp : 1 + c * t ≤ Real.exp (c * t) := by linarith [Real.add_one_le_exp (c * t)]
  have hpos : 0 < Real.exp (c * t) := Real.exp_pos _
  have hmul : r ≤ r0 * Real.exp (c * t) := by
    have h1 : r ≤ r0 * (1 + c * t) := by dsimp [t]; nlinarith
    have hr0 : 0 ≤ r0 := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hr0)
  have hsplit : Real.exp (-(c * r)) = Real.exp (-(c * r0)) * (Real.exp (c * t))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; dsimp [t]; ring
  rw [hsplit]
  have h2 := mul_le_mul_of_nonneg_right hmul (mul_nonneg (Real.exp_pos (-(c * r0))).le (inv_nonneg.mpr hpos.le))
  calc r * (Real.exp (-(c * r0)) * (Real.exp (c * t))⁻¹)
      ≤ r0 * Real.exp (c * t) * (Real.exp (-(c * r0)) * (Real.exp (c * t))⁻¹) := h2
    _ = r0 * Real.exp (-(c * r0)) := by field_simp [hpos.ne']

/-! ## Section 2: `ψ - θ` Bound on `[10^6, ∞)` & Unified `swChebS` -/

theorem psi_sub_theta_le_five_halves_sqrt {x : ℝ} (hx : 1000000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (5 / 2 : ℝ) * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hps := Chebyshev.psi_eq_theta_add_sum_theta hx2
  rw [hps, add_sub_cancel_left]
  set N := Nat.floor (Real.log x / Real.log 2)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx_ge : (138 / 10 : ℝ) ≤ Real.log x := log_1e6_ge.trans (Real.log_le_log (by norm_num) hx)
  have hN3 : 3 ≤ N := by
    rw [Nat.le_floor_iff (div_nonneg (by linarith) hlog2.le)]
    rw [le_div_iff₀ hlog2]; push_cast
    nlinarith [log_2_bounds.2]
  have hIcc_split : Finset.Icc 2 N = insert 2 (insert 3 (Finset.Icc 4 N)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  rw [hIcc_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h2 : Chebyshev.theta (x ^ ((1 : ℝ) / (2 : ℕ))) ≤ Real.log 4 * Real.sqrt x := by
    rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    exact Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x)
  have h3 : Chebyshev.theta (x ^ ((1 : ℝ) / (3 : ℕ))) ≤ Real.log 4 * ((1 / 10 : ℝ) * Real.sqrt x) := by
    have hle1 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / (3 : ℕ)))
    have hcube : (x ^ ((1 : ℝ) / (3 : ℕ))) ^ 6 ≤ ((1 / 10 : ℝ) * Real.sqrt x) ^ 6 := by
      have hr1 : (x ^ ((1 : ℝ) / (3 : ℕ))) ^ 6 = x ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      have hr2 : ((1 / 10 : ℝ) * Real.sqrt x) ^ 6 = (1 / 1000000 : ℝ) * x ^ (3 : ℕ) := by
        rw [mul_pow, show (Real.sqrt x) ^ 6 = ((Real.sqrt x) ^ 2) ^ 3 by ring, Real.sq_sqrt hx_pos.le]
        norm_num
      rw [hr1, hr2]; nlinarith [sq_nonneg x]
    have hpow : x ^ ((1 : ℝ) / (3 : ℕ)) ≤ (1 / 10 : ℝ) * Real.sqrt x := by
      by_contra hlt
      push Not at hlt
      have hnn : 0 ≤ (1 / 10 : ℝ) * Real.sqrt x := by positivity
      have hgt : ((1 / 10 : ℝ) * Real.sqrt x) ^ 6 < (x ^ ((1 : ℝ) / (3 : ℕ))) ^ 6 :=
        pow_lt_pow_left₀ hlt hnn (by decide)
      linarith
    exact hle1.trans (mul_le_mul_of_nonneg_left hpow (Real.log_nonneg (by norm_num)))
  have h4 : ∑ k ∈ Finset.Icc 4 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℕ))) ≤ (9 / 10 : ℝ) * Real.sqrt x := by
    have hterm : ∀ k ∈ Finset.Icc 4 N,
        Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℕ))) ≤ Real.log 4 * (x ^ ((1 : ℝ) / 4)) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hle1 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / (k : ℕ)))
      have hpow : x ^ ((1 : ℝ) / (k : ℕ)) ≤ x ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hkR)
      exact hle1.trans (mul_le_mul_of_nonneg_left hpow (Real.log_nonneg (by norm_num)))
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum1
    have hcard : ((N + 1 - 4 : ℕ) : ℝ) ≤ Real.log x / Real.log 2 := by
      have h1 : ((N + 1 - 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N + 1 - 4 ≤ N by lia)
      exact h1.trans (Nat.floor_le (div_nonneg (by linarith) hlog2.le))
    have hlog4_div : Real.log 4 / Real.log 2 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; field_simp [hlog2.ne']
    have hprod : ((N + 1 - 4 : ℕ) : ℝ) * (Real.log 4 * x ^ ((1 : ℝ) / 4)) ≤
        2 * Real.log x * x ^ ((1 : ℝ) / 4) := by
      have hnn : 0 ≤ Real.log 4 * x ^ ((1 : ℝ) / 4) := by positivity
      calc ((N + 1 - 4 : ℕ) : ℝ) * (Real.log 4 * x ^ ((1 : ℝ) / 4))
          ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right hcard hnn
        _ = (Real.log 4 / Real.log 2) * Real.log x * x ^ ((1 : ℝ) / 4) := by ring
        _ = 2 * Real.log x * x ^ ((1 : ℝ) / 4) := by rw [hlog4_div]
    -- Show `2 * log x * x^(1/4) ≤ (9/10) * √x`, i.e., `8 * u ≤ (9/10) * exp u` for `u = log x / 4 ≥ 3.45`
    set u := Real.log x / 4
    have hu : (345 / 100 : ℝ) ≤ u := by dsimp [u]; linarith
    have hexp_u : (315 / 10 : ℝ) * (1 + (u - 345 / 100)) ≤ Real.exp u := by
      have h1 : Real.exp u = Real.exp (345 / 100) * Real.exp (u - 345 / 100) := by
        rw [← Real.exp_add]; ring_nf
      rw [h1]
      exact mul_le_mul exp_3p45_ge (by linarith [Real.add_one_le_exp (u - 345 / 100)])
        (by linarith) (Real.exp_pos _).le
    have h8u : 8 * u ≤ (9 / 10 : ℝ) * Real.exp u := by nlinarith
    have hx14 : x ^ ((1 : ℝ) / 4) = Real.exp u := by
      rw [Real.rpow_def_of_pos hx_pos]; congr 1; dsimp [u]; ring
    have hsqrt_eq : Real.sqrt x = x ^ ((1 : ℝ) / 4) * Real.exp u := by
      rw [hx14, ← Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; dsimp [u]; ring
    have hfinal : 2 * Real.log x * x ^ ((1 : ℝ) / 4) ≤ (9 / 10 : ℝ) * Real.sqrt x := by
      rw [hsqrt_eq, show 2 * Real.log x = 8 * u by dsimp [u]; ring]
      nlinarith [Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 4)]
    exact (hsum1.trans hprod).trans hfinal
  have hlog4 := log_4_le
  nlinarith [Real.sqrt_nonneg x]

/-- Unified Chebyshev counting function: `θ(t)` below `10^6`, `ψ(t)` from `10^6` onward. -/
def swChebS (t : ℝ) : ℝ :=
  if t < 1000000 then Chebyshev.theta t else Chebyshev.psi t

theorem abs_swChebS_sub_le (hGRH : CitedPremises.UpstreamGRHPremise) {t : ℝ} (ht : 2980 ≤ t) :
    |swChebS t - t| ≤ (199 / 5000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
  unfold swChebS
  split_ifs with hlt
  · by_cases h1 : t ≤ 163844
    · exact abs_theta_sub_le_small ht h1
    · push Not at h1
      have h2 := abs_theta_sub_le_mid h1.le (by linarith)
      have hnn : 0 ≤ Real.sqrt t * (Real.log t) ^ 2 := by positivity
      linarith
  · push Not at hlt
    by_cases h19 : Real.exp 19 ≤ t
    · exact abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH t h19
    · push Not at h19
      have hmid := abs_theta_sub_le_mid (by linarith) (h19.le.trans exp_19_le_mid)
      have hdiff_nn : 0 ≤ Chebyshev.psi t - Chebyshev.theta t :=
        sub_nonneg.mpr (Chebyshev.theta_le_psi t)
      have hdiff_le := psi_sub_theta_le_five_halves_sqrt hlt
      have hlog_ge : (138 / 10 : ℝ) ≤ Real.log t :=
        log_1e6_ge.trans (Real.log_le_log (by norm_num) hlt)
      have hsq_ge : (190 : ℝ) ≤ (Real.log t) ^ 2 := by nlinarith
      have htri : |Chebyshev.psi t - t| ≤ |Chebyshev.psi t - Chebyshev.theta t| + |Chebyshev.theta t - t| := by
        have : Chebyshev.psi t - t = (Chebyshev.psi t - Chebyshev.theta t) + (Chebyshev.theta t - t) := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_of_nonneg hdiff_nn] at htri
      have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      have h1 : (5 / 2 : ℝ) * Real.sqrt t ≤ (14 / 1000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
        nlinarith
      nlinarith

private lemma theta_step_eq (m : ℕ) (hm : 1 ≤ m) :
    Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ) =
      if m.Prime then Real.log (m : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc (m : ℝ), Chebyshev.theta_eq_sum_Icc ((m - 1 : ℕ) : ℝ),
    Nat.floor_natCast, Nat.floor_natCast]
  have hIcc : Finset.Icc 0 m = insert m (Finset.Icc 0 (m - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  have hnot : m ∉ Finset.Icc 0 (m - 1) := by simp only [Finset.mem_Icc]; lia
  rw [hIcc, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp [hnot])]; ring
  · ring

private lemma psi_step_eq (m : ℕ) (hm : 1 ≤ m) :
    Chebyshev.psi (m : ℝ) - Chebyshev.psi ((m - 1 : ℕ) : ℝ) =
      ArithmeticFunction.vonMangoldt m := by
  rw [Chebyshev.psi_eq_sum_Icc (m : ℝ), Chebyshev.psi_eq_sum_Icc ((m - 1 : ℕ) : ℝ),
    Nat.floor_natCast, Nat.floor_natCast]
  have hIcc : Finset.Icc 0 m = insert m (Finset.Icc 0 (m - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  have hnot : m ∉ Finset.Icc 0 (m - 1) := by simp only [Finset.mem_Icc]; lia
  rw [hIcc, Finset.sum_insert hnot]; ring

theorem swChebS_step_ge_prime (m : ℕ) (hm : 1 ≤ m) :
    (if m.Prime then Real.log (m : ℝ) else 0) ≤
      swChebS (m : ℝ) - swChebS ((m - 1 : ℕ) : ℝ) := by
  unfold swChebS
  by_cases h1 : m < 1000000
  · have h1R : (m : ℝ) < 1000000 := by exact_mod_cast h1
    have h2R : ((m - 1 : ℕ) : ℝ) < 1000000 := by exact_mod_cast (show m - 1 < 1000000 by lia)
    simp only [h1R, h2R, ↓reduceIte]; rw [ theta_step_eq m hm]
  · by_cases h2 : m = 1000000
    · subst h2
      have hnp : ¬ (1000000 : ℕ).Prime := by norm_num
      simp only [hnp, ↓reduceIte]
      have h1R : ¬ ((1000000 : ℕ) : ℝ) < 1000000 := by norm_num
      have h2R : (((1000000 - 1 : ℕ) : ℝ)) < 1000000 := by norm_num
      simp only [h1R, h2R, ↓reduceIte]
      have hm1 : Chebyshev.theta (((1000000 - 1 : ℕ) : ℝ)) ≤ Chebyshev.theta ((1000000 : ℕ) : ℝ) :=
        Chebyshev.theta_mono (by norm_num)
      linarith [Chebyshev.theta_le_psi ((1000000 : ℕ) : ℝ)]
    · have hgt : 1000000 < m := by lia
      have h1R : ¬ (m : ℝ) < 1000000 := by
        push Not; exact_mod_cast (show 1000000 ≤ m by lia)
      have h2R : ¬ ((m - 1 : ℕ) : ℝ) < 1000000 := by
        push Not; exact_mod_cast (show 1000000 ≤ m - 1 by lia)
      simp only [h1R, h2R, ↓reduceIte]; rw [ psi_step_eq m hm]
      split_ifs with hp
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      · exact ArithmeticFunction.vonMangoldt_nonneg

theorem swChebS_step_sub_prime_le (m : ℕ) (hm : 1 ≤ m) :
    (swChebS (m : ℝ) - swChebS ((m - 1 : ℕ) : ℝ)) -
      (if m.Prime then Real.log (m : ℝ) else 0) ≤
    (if m = 1000000 then (5 / 2 : ℝ) * 1000 else 0) +
      (if ¬ m.Prime then ArithmeticFunction.vonMangoldt m else 0) := by
  unfold swChebS
  by_cases h1 : m < 1000000
  · have h1R : (m : ℝ) < 1000000 := by exact_mod_cast h1
    have h2R : ((m - 1 : ℕ) : ℝ) < 1000000 := by exact_mod_cast (show m - 1 < 1000000 by lia)
    simp only [h1R, h2R, ↓reduceIte]; rw [ theta_step_eq m hm, sub_self]
    have hnn : 0 ≤ (if ¬ m.Prime then ArithmeticFunction.vonMangoldt m else 0) := by
      by_cases hp : m.Prime <;> simp [hp, ArithmeticFunction.vonMangoldt_nonneg]
    have hne : m ≠ 1000000 := by lia
    simp only [hne, ↓reduceIte, zero_add]; exact hnn
  · by_cases h2 : m = 1000000
    · subst h2
      have hnp : ¬ (1000000 : ℕ).Prime := by norm_num
      have h1R : ¬ ((1000000 : ℕ) : ℝ) < 1000000 := by norm_num
      have h2R : (((1000000 - 1 : ℕ) : ℝ)) < 1000000 := by norm_num
      simp only [h1R, h2R, ↓reduceIte]
      simp only [hnp, not_false_eq_true, ↓reduceIte, sub_zero]
      have hstep0 : Chebyshev.theta ((1000000 : ℕ) : ℝ) = Chebyshev.theta (((1000000 - 1 : ℕ) : ℝ)) := by
        have h := theta_step_eq 1000000 (by decide)
        simp only [hnp, ↓reduceIte] at h; linarith
      rw [← hstep0]
      have hps := psi_sub_theta_le_five_halves_sqrt (x := (1000000 : ℝ)) (by norm_num)
      have hsq : Real.sqrt (1000000 : ℝ) = 1000 := by
        rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq] at hps
      have hv_nn : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt 1000000 := ArithmeticFunction.vonMangoldt_nonneg
      norm_num at hps ⊢; linarith
    · have hgt : 1000000 < m := by lia
      have h1R : ¬ (m : ℝ) < 1000000 := by
        push Not; exact_mod_cast (show 1000000 ≤ m by lia)
      have h2R : ¬ ((m - 1 : ℕ) : ℝ) < 1000000 := by
        push Not; exact_mod_cast (show 1000000 ≤ m - 1 by lia)
      simp only [h1R, h2R, ↓reduceIte]; rw [ psi_step_eq m hm]
      simp only [h2, ↓reduceIte, zero_add]
      split_ifs with hp
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; linarith
      · linarith

/-! ## Section 3: Analytic Prime-Power Moments (`normPrimePowerReal`) -/

def normPrimePowerReal (k : ℕ) (r : ℝ) : ℝ :=
  (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp r))).filter Nat.Prime, (p : ℝ) ^ k) /
    Real.exp (((k + 1 : ℕ) : ℝ) * r)

def nppMainLo (k : ℕ) (r : ℝ) : ℝ :=
  let d := ((k + 1 : ℕ) : ℝ) * r
  1 / d + 1 / d ^ 2 + 2 / d ^ 3 + 6 / d ^ 4

def nppMainHi (k : ℕ) (r : ℝ) : ℝ :=
  let d := ((k + 1 : ℕ) : ℝ) * r
  1 / d + 1 / d ^ 2 + 2 / d ^ 3 + 8 / d ^ 4

def nppErr (k : ℕ) (r : ℝ) : ℝ :=
  (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * r * Real.exp (-r / 2) +
    2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * (r - 8)))

def nppErrTight (k : ℕ) (r : ℝ) : ℝ :=
  (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * r * Real.exp (-r / 2) +
    (3 / 5 : ℝ) * Real.exp (-(((k + 1 : ℕ) : ℝ) * (r - 8)))

theorem nppErrTight_le_nppErr (k : ℕ) (r : ℝ) : nppErrTight k r ≤ nppErr k r := by
  unfold nppErrTight nppErr
  linarith [Real.exp_pos (-(((k + 1 : ℕ) : ℝ) * (r - 8)))]

/-- Upper and lower antiderivative bounds for `∫_8^r exp(q u) / u du` (`q ≥ 2`, `r ≥ 8`). -/
theorem integral_exp_div_bounds {q r : ℝ} (hq : 2 ≤ q) (hr : 8 ≤ r) :
    let G : ℝ → ℝ := fun u => Real.exp (q * u) *
      (1 / (q * u) + 1 / (q * u) ^ 2 + 2 / (q * u) ^ 3 + 6 / (q * u) ^ 4)
    let F : ℝ → ℝ := fun u => Real.exp (q * u) *
      (1 / (q * u) + 1 / (q * u) ^ 2 + 2 / (q * u) ^ 3 + 8 / (q * u) ^ 4)
    G r - G 8 ≤ (∫ u in (8 : ℝ)..r, Real.exp (q * u) / u) ∧
      (∫ u in (8 : ℝ)..r, Real.exp (q * u) / u) ≤ F r - F 8 := by
  intro G F
  have hderiv_gen : ∀ (c : ℝ) (u : ℝ), 0 < u →
      HasDerivAt (fun x => Real.exp (q * x) *
        (1 / (q * x) + 1 / (q * x) ^ 2 + 2 / (q * x) ^ 3 + c / (q * x) ^ 4))
        ((Real.exp (q * u) / u) * (1 + ((c - 6) * (q * u) - 4 * c) / (q * u) ^ 4)) u := by
    intro c u hu
    have hq0 : q ≠ 0 := by linarith
    have hu0 : u ≠ 0 := hu.ne'
    have hqu0 : q * u ≠ 0 := mul_ne_zero hq0 hu0
    have hlin : HasDerivAt (fun x => q * x) q u := by
      simpa using (hasDerivAt_id' u).const_mul q
    have hexp : HasDerivAt (fun x => Real.exp (q * x)) (Real.exp (q * u) * q) u :=
      (Real.hasDerivAt_exp (q * u)).comp u hlin
    have hd1 : HasDerivAt (fun x => 1 / (q * x)) (-q / (q * u) ^ 2) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).div hlin hqu0
      convert h using 1; ring
    have hd2 : HasDerivAt (fun x => 1 / (q * x) ^ 2) (-2 * q / (q * u) ^ 3) u := by
      have hp : HasDerivAt (fun x => (q * x) ^ 2) (2 * (q * u) * q) u := by
        convert hlin.pow 2 using 1; norm_num
      have h := (hasDerivAt_const u (1 : ℝ)).div hp (pow_ne_zero 2 hqu0)
      convert h using 1; field_simp [hqu0]; ring
    have hd3 : HasDerivAt (fun x => 2 / (q * x) ^ 3) (-6 * q / (q * u) ^ 4) u := by
      have hp : HasDerivAt (fun x => (q * x) ^ 3) (3 * (q * u) ^ 2 * q) u := by
        convert hlin.pow 3 using 1
      have h := (hasDerivAt_const u (2 : ℝ)).div hp (pow_ne_zero 3 hqu0)
      convert h using 1; field_simp [hqu0]; ring
    have hd4 : HasDerivAt (fun x => c / (q * x) ^ 4) (-4 * c * q / (q * u) ^ 5) u := by
      have hp : HasDerivAt (fun x => (q * x) ^ 4) (4 * (q * u) ^ 3 * q) u := by
        convert hlin.pow 4 using 1
      have h := (hasDerivAt_const u c).div hp (pow_ne_zero 4 hqu0)
      convert h using 1; field_simp [hqu0]; ring
    have hsum : HasDerivAt (fun x => 1 / (q * x) + 1 / (q * x) ^ 2 + 2 / (q * x) ^ 3 + c / (q * x) ^ 4)
        (-q / (q * u) ^ 2 + -2 * q / (q * u) ^ 3 + -6 * q / (q * u) ^ 4 + -4 * c * q / (q * u) ^ 5) u :=
      ((hd1.add hd2).add hd3).add hd4
    have hmul := hexp.mul hsum
    convert hmul using 1
    field_simp [hq0, hu0, hqu0]; ring
  have hint_mid : IntervalIntegrable (fun u => Real.exp (q * u) / u) MeasureTheory.volume 8 r := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div continuousOn_id ?_
    intro u hu; rw [Set.uIcc_of_le hr] at hu; linarith [hu.1]
  have hint_deriv : ∀ c : ℝ, IntervalIntegrable
      (fun u => (Real.exp (q * u) / u) * (1 + ((c - 6) * (q * u) - 4 * c) / (q * u) ^ 4))
      MeasureTheory.volume 8 r := by
    intro c
    refine ContinuousOn.intervalIntegrable ?_
    have hq0 : ∀ u ∈ Set.uIcc (8 : ℝ) r, u ≠ 0 := by
      intro u hu; rw [Set.uIcc_of_le hr] at hu; linarith [hu.1]
    have hqu0 : ∀ u ∈ Set.uIcc (8 : ℝ) r, (q * u) ^ 4 ≠ 0 := by
      intro u hu; rw [Set.uIcc_of_le hr] at hu; exact pow_ne_zero 4 (by nlinarith [hu.1])
    fun_prop (disch := assumption)
  have hG_eq : (∫ u in (8 : ℝ)..r,
      (Real.exp (q * u) / u) * (1 + ((6 - 6) * (q * u) - 4 * 6) / (q * u) ^ 4)) = G r - G 8 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) (hint_deriv 6)
    rw [Set.uIcc_of_le hr] at hu
    exact hderiv_gen 6 u (by linarith [hu.1])
  have hF_eq : (∫ u in (8 : ℝ)..r,
      (Real.exp (q * u) / u) * (1 + ((8 - 6) * (q * u) - 4 * 8) / (q * u) ^ 4)) = F r - F 8 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) (hint_deriv 8)
    rw [Set.uIcc_of_le hr] at hu
    exact hderiv_gen 8 u (by linarith [hu.1])
  constructor
  · rw [← hG_eq]
    refine intervalIntegral.integral_mono_on hr (hint_deriv 6) hint_mid fun u hu => ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have hqu : 16 ≤ q * u := by nlinarith [hu.1]
    have hfac : 1 + ((6 - 6) * (q * u) - 4 * 6) / (q * u) ^ 4 ≤ 1 := by
      have hneg : ((6 - 6) * (q * u) - 4 * 6) / (q * u) ^ 4 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    calc (Real.exp (q * u) / u) * (1 + ((6 - 6) * (q * u) - 4 * 6) / (q * u) ^ 4)
        ≤ (Real.exp (q * u) / u) * 1 := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = Real.exp (q * u) / u := mul_one _
  · rw [← hF_eq]
    refine intervalIntegral.integral_mono_on hr hint_mid (hint_deriv 8) fun u hu => ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have hqu : 16 ≤ q * u := by nlinarith [hu.1]
    have hfac : 1 ≤ 1 + ((8 - 6) * (q * u) - 4 * 8) / (q * u) ^ 4 := by
      have hpos : 0 ≤ ((8 - 6) * (q * u) - 4 * 8) / (q * u) ^ 4 :=
        div_nonneg (by linarith) (by positivity)
      linarith
    calc Real.exp (q * u) / u
        = (Real.exp (q * u) / u) * 1 := (mul_one _).symm
      _ ≤ (Real.exp (q * u) / u) * (1 + ((8 - 6) * (q * u) - 4 * 8) / (q * u) ^ 4) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)

/-- General discrete Abel summation identity for any step function `S : ℝ → ℝ` against `t ↦ t`. -/
theorem abel_sum_step_fn {A M : ℕ} (hAM : A < M) (S : ℝ → ℝ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ioc A M, (S (m : ℝ) - S ((m - 1 : ℕ) : ℝ)) * f m) =
      (∑ m ∈ Finset.Ioc A M, f m) +
      (S (M : ℝ) - (M : ℝ)) * f M -
      (S (A : ℝ) - (A : ℝ)) * f (A + 1) -
      ∑ m ∈ Finset.Ico (A + 1) M, (S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show A + 1 ≤ M by lia)
  induction d with
  | zero =>
    simp only [add_zero]
    have hIoc : Finset.Ioc A (A + 1) = {A + 1} := by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; lia
    have hIco : Finset.Ico (A + 1) (A + 1) = ∅ := Finset.Ico_eq_empty_of_le le_rfl
    rw [hIoc, hIco, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty]
    simp only [Nat.add_sub_cancel]; push_cast; ring
  | succ d' ih =>
    have h1 : A + 1 + (d' + 1) = (A + 1 + d') + 1 := by lia
    rw [h1]
    have hIoc : Finset.Ioc A ((A + 1 + d') + 1) = insert ((A + 1 + d') + 1) (Finset.Ioc A (A + 1 + d')) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; lia
    have hnot : (A + 1 + d') + 1 ∉ Finset.Ioc A (A + 1 + d') := by simp only [Finset.mem_Ioc]; lia
    have hIco : Finset.Ico (A + 1) ((A + 1 + d') + 1) =
        insert (A + 1 + d') (Finset.Ico (A + 1) (A + 1 + d')) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    have hnot2 : A + 1 + d' ∉ Finset.Ico (A + 1) (A + 1 + d') := by simp only [Finset.mem_Ico]; lia
    rw [hIoc, Finset.sum_insert hnot, Finset.sum_insert hnot, hIco, Finset.sum_insert hnot2, ih (by lia)]
    simp only [Nat.add_sub_cancel]; push_cast; ring

theorem sum_pow_le_integral_add (k n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ k ≤ (n : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ k := by
  induction n with
  | zero => simp
  | succ n' ih =>
    have hIcc : Finset.Icc 1 (n' + 1) = insert (n' + 1) (Finset.Icc 1 n') := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hnot : n' + 1 ∉ Finset.Icc 1 n' := by simp only [Finset.mem_Icc]; lia
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : ((n' : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) + (n' : ℝ) ^ k ≤
        (((n' + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
      have hderiv : ∀ t ∈ Set.uIcc (n' : ℝ) ((n' + 1 : ℕ) : ℝ),
          HasDerivAt (fun x => x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (t ^ k) t := by
        intro t _
        have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h := (hasDerivAt_pow (k + 1) t).div_const ((k + 1 : ℕ) : ℝ)
        simp only [Nat.add_sub_cancel] at h
        convert h using 1; field_simp [hk0]
      have hint1 : IntervalIntegrable (fun x : ℝ => x ^ k) MeasureTheory.volume (n' : ℝ) ((n' + 1 : ℕ) : ℝ) :=
        (continuous_pow k).intervalIntegrable _ _
      have hint0 : IntervalIntegrable (fun _ : ℝ => (n' : ℝ) ^ k) MeasureTheory.volume (n' : ℝ) ((n' + 1 : ℕ) : ℝ) :=
        continuous_const.intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
      have hle : (n' : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hmono := intervalIntegral.integral_mono_on hle hint0 hint1 fun t ht =>
        pow_le_pow_left₀ (Nat.cast_nonneg n') ht.1 k
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hsub1 : ((n' + 1 : ℕ) : ℝ) - (n' : ℝ) = 1 := by push_cast; ring
      rw [hsub1, one_mul, hftc] at hmono
      linarith
    linarith

/-- Change of variables `∫_{e^a}^{e^b} (t^k / log t) dt = ∫_a^b (exp((k+1) u) / u) du`. -/
private lemma integral_pow_div_log_eq_exp {k : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ t in Real.exp a..Real.exp b, t ^ k / Real.log t) =
      ∫ u in a..b, Real.exp (((k + 1 : ℕ) : ℝ) * u) / u := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ k / Real.log t) (Real.exp '' Set.uIcc a b) := by
    refine (continuousOn_pow k).div (Real.continuousOn_log.mono ?_) ?_
    · rintro t ⟨u, _, rfl⟩; exact (Real.exp_pos u).ne'
    · rintro t ⟨u, hu, rfl⟩; change Real.log (Real.exp u) ≠ 0; rw [Real.log_exp]
      rw [Set.uIcc_of_le hab] at hu; linarith [hu.1]
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := Real.exp) (f' := Real.exp) (g := fun t : ℝ => t ^ k / Real.log t)
    (fun u _ => Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn hcont
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Function.comp_apply]
  rw [Real.log_exp, ← Real.exp_nat_mul]
  have hmul : Real.exp ((k : ℝ) * u) / u * Real.exp u = Real.exp (((k + 1 : ℕ) : ℝ) * u) / u := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; push_cast; ring
  exact hmul

/-- Derivative and monotonicity of `t ↦ t^k / log t` on `[e, ∞)` (`k ≥ 1`). -/
private lemma hasDerivAt_pow_div_log {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : Real.exp 1 ≤ t) :
    HasDerivAt (fun x : ℝ => x ^ k / Real.log x)
      ((t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t)) t := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht
  have hlog0 : Real.log t ≠ 0 := by linarith
  have h := (hasDerivAt_pow k t).div (Real.hasDerivAt_log ht0.ne') hlog0
  convert h using 1
  have htk : t ^ k = t * t ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by lia, pow_succ']
  rw [htk]; field_simp [ht0.ne', hlog0]

private lemma pow_div_log_mono {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x ^ k / Real.log x ≤ y ^ k / Real.log y := by
  have hmono : MonotoneOn (fun t : ℝ => t ^ k / Real.log t) (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_pow_div_log hk (hx.trans ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      exact (hasDerivAt_pow_div_log hk (hx.trans (interior_subset ht).1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hasDerivAt_pow_div_log hk (hx.trans ht'.1)).deriv]
      have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) (hx.trans ht'.1)
      have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr (hx.trans ht'.1)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hinv : 1 / Real.log t ≤ 1 := (div_le_one (by linarith)).mpr hlog1
      exact mul_nonneg (div_nonneg (pow_nonneg ht0.le _) (by linarith)) (by linarith)
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- Exact integral of `√t * (log t)² * f'(t) = t^(k-1/2) * (k log t - 1)` from `0` to `X`! -/
private lemma integral_err_le {k : ℕ} (hk : 1 ≤ k) {A X : ℝ} (hA : Real.exp 8 ≤ A) (hAX : A ≤ X) :
    (∫ t in A..X, Real.sqrt t * (Real.log t) ^ 2 *
      ((t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t))) ≤
    X ^ ((k : ℝ) + 1 / 2) *
      (((2 * k : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) * Real.log X -
        ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 8) hA
  set α : ℝ := (k : ℝ) + 1 / 2
  have hα_pos : 0 < α := by dsimp [α]; positivity
  -- Antiderivative `H(t) = t^α * (k * log t / α - k / α^2 - 1 / α)` has `H'(t) = t^(α-1) * (k log t - 1)`!
  let H : ℝ → ℝ := fun t => t ^ α * ((k : ℝ) * Real.log t / α - (k : ℝ) / α ^ 2 - 1 / α)
  have hH_deriv : ∀ t ∈ Set.uIcc A X,
      HasDerivAt H (Real.sqrt t * (Real.log t) ^ 2 *
        ((t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t))) t := by
    intro t ht
    rw [Set.uIcc_of_le hAX] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have hlog8 : 8 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr (hA.trans ht.1)
    have hlog0 : Real.log t ≠ 0 := by linarith
    have hp : HasDerivAt (fun x : ℝ => x ^ α) (α * t ^ (α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have hl : HasDerivAt (fun x : ℝ => (k : ℝ) * Real.log x / α - (k : ℝ) / α ^ 2 - 1 / α)
        ((k : ℝ) * t⁻¹ / α) t := by
      have h1 : HasDerivAt (fun x : ℝ => (k : ℝ) * Real.log x / α) ((k : ℝ) * t⁻¹ / α) t :=
        ((Real.hasDerivAt_log ht0.ne').const_mul (k : ℝ)).div_const α
      simpa using (h1.sub_const ((k : ℝ) / α ^ 2)).sub_const (1 / α)
    have hm := hp.mul hl
    convert hm using 1
    have hpow : Real.sqrt t * t ^ (k - 1) = t ^ (α - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add ht0]
      congr 1; dsimp [α]
      have hkR : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk]; simp
      rw [hkR]; ring
    have hpow2 : t ^ α * t⁻¹ = t ^ (α - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, sub_eq_add_neg]
    calc Real.sqrt t * Real.log t ^ 2 * (t ^ (k - 1) / Real.log t * (↑k - 1 / Real.log t))
        = (Real.sqrt t * t ^ (k - 1)) * ((k : ℝ) * Real.log t - 1) := by field_simp [hlog0]
      _ = t ^ (α - 1) * ((k : ℝ) * Real.log t - 1) := by rw [hpow]
      _ = α * t ^ (α - 1) * ((k : ℝ) * Real.log t / α - (k : ℝ) / α ^ 2 - 1 / α) +
          t ^ α * ((k : ℝ) * t⁻¹ / α) := by
        have : t ^ α * ((k : ℝ) * t⁻¹ / α) = t ^ (α - 1) * ((k : ℝ) / α) := by
          rw [← hpow2]; ring
        rw [this]; field_simp [hα_pos.ne']; ring
  have hint : IntervalIntegrable (fun t => Real.sqrt t * (Real.log t) ^ 2 *
      ((t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t))) MeasureTheory.volume A X := by
    refine ContinuousOn.intervalIntegrable ?_
    have h0 : ∀ t ∈ Set.uIcc A X, t ≠ 0 := by
      intro t ht; rw [Set.uIcc_of_le hAX] at ht; linarith [ht.1]
    have hl0 : ∀ t ∈ Set.uIcc A X, Real.log t ≠ 0 := by
      intro t ht; rw [Set.uIcc_of_le hAX] at ht
      have := (Real.le_log_iff_exp_le (lt_of_lt_of_le hA0 ht.1)).mpr (hA.trans ht.1); linarith
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint]
  have hHA_nn : 0 ≤ H A := by
    dsimp [H]
    have hlog8 : 8 ≤ Real.log A := (Real.le_log_iff_exp_le hA0).mpr hA
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hinner : 0 ≤ (k : ℝ) * Real.log A / α - (k : ℝ) / α ^ 2 - 1 / α := by
      have hα1 : (3 / 2 : ℝ) ≤ α := by dsimp [α]; linarith
      have : (k : ℝ) * Real.log A / α - (k : ℝ) / α ^ 2 - 1 / α =
          ((k : ℝ) * Real.log A * α - (k : ℝ) - α) / α ^ 2 := by field_simp [hα_pos.ne']
      rw [this]
      have hkl : 8 * (k : ℝ) ≤ (k : ℝ) * Real.log A := by nlinarith
      exact div_nonneg (by dsimp [α]; nlinarith) (sq_nonneg α)
    exact mul_nonneg (Real.rpow_nonneg hA0.le α) hinner
  have hHX_eq : H X = X ^ ((k : ℝ) + 1 / 2) *
      (((2 * k : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) * Real.log X -
        ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
    dsimp [H, α]
    congr 1
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
    push_cast; field_simp [hne, hne2]; ring
  linarith

/-- Core Abel summation sandwich on `∑_{m ∈ Ioc A M} (S(m) - S(m-1)) * (m^k / log m)`
    for any `S : ℝ → ℝ` satisfying `|S(t) - t| ≤ (199/5000) √t (log t)²` on `[2980, ∞)`. -/
private lemma sum_Ioc_integral_eq (f : ℝ → ℝ) (A M : ℕ) (hAM : A ≤ M)
    (hint : ∀ n : ℕ, A ≤ n → n < M → IntervalIntegrable f MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ)) :
    (∑ m ∈ Finset.Ioc A M, ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), f t) = ∫ t in (A : ℝ)..(M : ℝ), f t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAM
  induction d with
  | zero => simp
  | succ d' ih =>
    have hI : Finset.Ioc A (A + (d' + 1)) = insert (A + d' + 1) (Finset.Ioc A (A + d')) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; lia
    have hni : A + d' + 1 ∉ Finset.Ioc A (A + d') := by simp only [Finset.mem_Ioc]; lia
    rw [hI, Finset.sum_insert hni, ih (by lia) (fun n hn1 hn2 => hint n hn1 (by lia))]
    simp only [Nat.add_sub_cancel]
    have hfull : IntervalIntegrable f MeasureTheory.volume (A : ℝ) ((A + d' : ℕ) : ℝ) := by
      clear ih hI hni
      induction d' with
      | zero => simp
      | succ e ihe =>
        exact (ihe (by lia) (fun n hn1 hn2 => hint n hn1 (by lia))).trans
          (hint (A + e) (by lia) (by lia))
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hfull (hint (A + d') (by lia) (by lia))

private lemma sum_Ico_integral_eq (f : ℝ → ℝ) (A M : ℕ) (hAM : A ≤ M)
    (hint : ∀ n : ℕ, A ≤ n → n < M → IntervalIntegrable f MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ)) :
    (∑ m ∈ Finset.Ico A M, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t) = ∫ t in (A : ℝ)..(M : ℝ), f t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAM
  induction d with
  | zero => simp
  | succ d' ih =>
    have hI : Finset.Ico A (A + (d' + 1)) = insert (A + d') (Finset.Ico A (A + d')) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    have hni : A + d' ∉ Finset.Ico A (A + d') := by simp only [Finset.mem_Ico]; lia
    rw [hI, Finset.sum_insert hni, ih (by lia) (fun n hn1 hn2 => hint n hn1 (by lia))]
    have hfull : IntervalIntegrable f MeasureTheory.volume (A : ℝ) ((A + d' : ℕ) : ℝ) := by
      clear ih hI hni
      induction d' with
      | zero => simp
      | succ e ihe =>
        exact (ihe (by lia) (fun n hn1 hn2 => hint n hn1 (by lia))).trans
          (hint (A + e) (by lia) (by lia))
    rw [add_comm, show A + (d' + 1) = (A + d') + 1 by lia]
    exact intervalIntegral.integral_add_adjacent_intervals hfull (hint (A + d') (by lia) (by lia))

private lemma intervalIntegrable_pow_div_log (k : ℕ) {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => t ^ k / Real.log t) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (continuousOn_pow k).div (Real.continuousOn_log.mono ?_) ?_
  · intro t ht; rw [Set.uIcc_of_le hab] at ht; exact (lt_of_lt_of_le (Real.exp_pos 1) (ha.trans ht.1)).ne'
  · intro t ht; rw [Set.uIcc_of_le hab] at ht
    have ht0 := lt_of_lt_of_le (Real.exp_pos 1) (ha.trans ht.1)
    have h1 := (Real.le_log_iff_exp_le ht0).mpr (ha.trans ht.1)
    change Real.log t ≠ 0; linarith

private lemma intervalIntegrable_pow_div_log_deriv (k : ℕ) {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t)) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  have hlog : ContinuousOn Real.log (Set.uIcc a b) := Real.continuousOn_log.mono fun t ht => by
    rw [Set.uIcc_of_le hab] at ht; exact (lt_of_lt_of_le (Real.exp_pos 1) (ha.trans ht.1)).ne'
  have hlog0 : ∀ t ∈ Set.uIcc a b, Real.log t ≠ 0 := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    have ht0 := lt_of_lt_of_le (Real.exp_pos 1) (ha.trans ht.1)
    have h1 := (Real.le_log_iff_exp_le ht0).mpr (ha.trans ht.1)
    change Real.log t ≠ 0; linarith
  exact ((continuousOn_pow (k - 1)).div hlog hlog0).mul
    (continuousOn_const.sub (continuousOn_const.div hlog hlog0))

private lemma intervalIntegrable_err_integrand (k : ℕ) {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt t * (Real.log t) ^ 2 *
      ((t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t))) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  have hlog : ContinuousOn Real.log (Set.uIcc a b) := Real.continuousOn_log.mono fun t ht => by
    rw [Set.uIcc_of_le hab] at ht; exact (lt_of_lt_of_le (Real.exp_pos 1) (ha.trans ht.1)).ne'
  have hlog0 : ∀ t ∈ Set.uIcc a b, Real.log t ≠ 0 := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    have ht0 := lt_of_lt_of_le (Real.exp_pos 1) (ha.trans ht.1)
    have h1 := (Real.le_log_iff_exp_le ht0).mpr (ha.trans ht.1)
    change Real.log t ≠ 0; linarith
  exact ((Real.continuous_sqrt.continuousOn).mul (hlog.pow 2)).mul
    (((continuousOn_pow (k - 1)).div hlog hlog0).mul
      (continuousOn_const.sub (continuousOn_const.div hlog hlog0)))

/-- Core Abel summation sandwich on `∑_{m ∈ Ioc A M} (S(m) - S(m-1)) * (m^k / log m)`
    for any `S : ℝ → ℝ` satisfying `|S(t) - t| ≤ (199/5000) √t (log t)²` on `[2980, e^r]`. -/
private lemma abel_bdyA_le {k : ℕ} (hk12 : k ≤ 12) {S : ℝ → ℝ}
    (hSA : |S 2980 - 2980| ≤ (199 / 5000 : ℝ) * Real.sqrt 2980 * (Real.log 2980) ^ 2) :
    |(S 2980 - 2980) * ((2981 : ℝ) ^ k / Real.log 2981)| ≤
      (6 / 1000 : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * 8) := by
  have hfA1_nn : 0 ≤ (2981 : ℝ) ^ k / Real.log 2981 :=
    div_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  rw [abs_mul, abs_of_nonneg hfA1_nn]
  have hsq_le : Real.sqrt 2980 ≤ 55 := by rw [Real.sqrt_le_iff]; norm_num
  have hlogA_le : Real.log 2980 ≤ 8 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith only [exp_8_bounds.1]
  have hlogA1_ge : 8 ≤ Real.log 2981 := by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith only [exp_8_bounds.2]
  have hpow_rat : (2981 : ℝ) ^ k ≤ (101 / 100 : ℝ) * (Real.exp 8) ^ k := by
    have hbase : (2981 : ℝ) / Real.exp 8 ≤ (10001 / 10000 : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos 8)]; linarith only [exp_8_bounds.1]
    have hp1 : ((2981 : ℝ) / Real.exp 8) ^ k ≤ (10001 / 10000 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase k
    have hp2 : (10001 / 10000 : ℝ) ^ k ≤ (10001 / 10000 : ℝ) ^ 12 :=
      pow_le_pow_right₀ (by norm_num) hk12
    have hp3 : (10001 / 10000 : ℝ) ^ 12 ≤ (101 / 100 : ℝ) := by norm_num
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 8) k)] at hp1
    exact hp1.trans (mul_le_mul_of_nonneg_right (hp2.trans hp3) (pow_nonneg (Real.exp_pos 8).le k))
  have heq_pow : Real.exp (((k + 1 : ℕ) : ℝ) * 8) = Real.exp 8 * (Real.exp 8) ^ k := by
    rw [← Real.exp_nat_mul]; push_cast
    rw [show ((k : ℝ) + 1) * 8 = 8 + (k : ℝ) * 8 by ring, Real.exp_add]
  have hSA' : |S 2980 - 2980| ≤ (199 / 5000 : ℝ) * 55 * 64 := by
    have hl0 : 0 ≤ Real.log 2980 := Real.log_nonneg (by norm_num)
    have hsq2 : (Real.log 2980) ^ 2 ≤ 64 := by nlinarith only [hl0, hlogA_le]
    nlinarith only [hSA, hsq_le, hsq2, Real.sqrt_nonneg (2980 : ℝ)]
  have hfA1_le : (2981 : ℝ) ^ k / Real.log 2981 ≤ (101 / 100 : ℝ) * (Real.exp 8) ^ k / 8 :=
    div_le_div₀ (by positivity) hpow_rat (by norm_num) hlogA1_ge
  have hprod := mul_le_mul hSA' hfA1_le hfA1_nn (by norm_num)
  rw [heq_pow]
  have he8_lo : (2980 : ℝ) ≤ Real.exp 8 := by linarith only [exp_8_bounds.1]
  have hconst : (199 / 5000 : ℝ) * 55 * 64 * ((101 / 100 : ℝ) / 8) ≤ (6 / 1000 : ℝ) * 2980 := by norm_num
  have hpow_nn : 0 ≤ (Real.exp 8) ^ k := pow_nonneg (Real.exp_pos 8).le k
  calc |S 2980 - 2980| * ((2981 : ℝ) ^ k / Real.log 2981)
      ≤ ((199 / 5000 : ℝ) * 55 * 64) * ((101 / 100 : ℝ) * (Real.exp 8) ^ k / 8) := hprod
    _ = ((199 / 5000 : ℝ) * 55 * 64 * ((101 / 100 : ℝ) / 8)) * (Real.exp 8) ^ k := by ring
    _ ≤ ((6 / 1000 : ℝ) * 2980) * (Real.exp 8) ^ k := mul_le_mul_of_nonneg_right hconst hpow_nn
    _ ≤ ((6 / 1000 : ℝ) * Real.exp 8) * (Real.exp 8) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he8_lo (by norm_num)) hpow_nn
    _ = (6 / 1000 : ℝ) * (Real.exp 8 * (Real.exp 8) ^ k) := by ring

private lemma abel_prime_pow_sandwich {k : ℕ} (hk : 1 ≤ k) (hk12 : k ≤ 12)
    {r : ℝ} (hr : 8 ≤ r) (S : ℝ → ℝ)
    (hS : ∀ t : ℝ, 2980 ≤ t → t ≤ Real.exp r →
      |S t - t| ≤ (199 / 5000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2) :
    let A := Nat.floor (Real.exp 8)
    let M := Nat.floor (Real.exp r)
    let X := Real.exp r
    let T := ∑ m ∈ Finset.Ioc A M, (S (m : ℝ) - S ((m - 1 : ℕ) : ℝ)) * ((m : ℝ) ^ k / Real.log (m : ℝ))
    let q : ℝ := ((k + 1 : ℕ) : ℝ)
    let E_err : ℝ := (199 / 5000 : ℝ) * X ^ ((k : ℝ) + 1 / 2) *
      ((((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r -
        ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2))
    let fX : ℝ := X ^ k / r
    let bdyA : ℝ := (6 / 1000 : ℝ) * Real.exp (q * 8)
    (Real.exp (q * r) * nppMainLo k r - Real.exp (q * 8) * nppMainLo k 8 - fX - E_err - bdyA ≤ T) ∧
      (T ≤ Real.exp (q * r) * nppMainHi k r + fX + E_err + bdyA) := by
  intro A M X T q E_err fX bdyA
  have hA_eq : A = 2980 := by
    dsimp [A]; rw [Nat.floor_eq_iff (Real.exp_pos 8).le]; push_cast
    exact ⟨by linarith [exp_8_bounds.1], by linarith [exp_8_bounds.2]⟩
  have hX_ge8 : Real.exp 8 ≤ X := Real.exp_le_exp.mpr hr
  have hX_pos : 0 < X := Real.exp_pos r
  have hAM_le : A ≤ M := Nat.floor_mono hX_ge8
  have hM_le_X : (M : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hX_lt_M1 : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
  have hA_le_e8 : (A : ℝ) ≤ Real.exp 8 := Nat.floor_le (Real.exp_pos 8).le
  have he8_lt_A1 : Real.exp 8 < (A : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp 8)
  have hq2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ k + 1 by lia)
  have hint_bds := integral_exp_div_bounds hq2 hr
  have hf_eq : (∫ t in Real.exp 8..X, t ^ k / Real.log t) = ∫ u in (8 : ℝ)..r, Real.exp (q * u) / u :=
    integral_pow_div_log_eq_exp (by norm_num) hr
  have hfX_pos : 0 ≤ fX := by dsimp [fX]; positivity
  have hA_ge_e1 : Real.exp 1 ≤ (A : ℝ) := by
    have he1 : Real.exp 1 ≤ 3 := by
      have := exp_le_of_hi18 1 1 (by decide) (by decide) 3 (by
        have hv : expPosHi18 1 1 ≤ 3 * SW18 := by decide +kernel
        rw [div_le_iff₀ SW18_real_pos]; exact_mod_cast hv)
      simpa using this
    rw [hA_eq]; push_cast; linarith
  by_cases hAM : A < M
  · let f : ℕ → ℝ := fun m => (m : ℝ) ^ k / Real.log (m : ℝ)
    have hT_eq : T = (∑ m ∈ Finset.Ioc A M, f m) +
        (S (M : ℝ) - (M : ℝ)) * f M - (S (A : ℝ) - (A : ℝ)) * f (A + 1) -
        ∑ m ∈ Finset.Ico (A + 1) M, (S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m) :=
      abel_sum_step_fn hAM S f
    have hsum_ge_int : (∫ t in (A : ℝ)..(M : ℝ), t ^ k / Real.log t) ≤ ∑ m ∈ Finset.Ioc A M, f m := by
      have hstep : ∀ m ∈ Finset.Ioc A M,
          (∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), t ^ k / Real.log t) ≤ f m := by
        intro m hm
        simp only [Finset.mem_Ioc] at hm
        have hm1 : (A : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ m - 1 by lia)
        have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show m - 1 ≤ m by lia)
        have hmono := intervalIntegral.integral_mono_on hle
          (intervalIntegrable_pow_div_log k (hA_ge_e1.trans hm1) hle)
          (continuous_const.intervalIntegrable _ _) fun t ht =>
          pow_div_log_mono hk (hA_ge_e1.trans (hm1.trans ht.1)) ht.2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hsub1 : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
          have : m = (m - 1) + 1 := by lia
          conv_lhs => rw [this]
          push_cast; ring
        rw [hsub1, one_mul] at hmono; exact hmono
      rw [← sum_Ioc_integral_eq _ A M hAM_le (fun n hn _ =>
        intervalIntegrable_pow_div_log k (hA_ge_e1.trans (Nat.cast_le.mpr hn)) (by push_cast; linarith))]
      exact Finset.sum_le_sum hstep
    have hsum_le_int : ∑ m ∈ Finset.Ioc A M, f m ≤
        (∫ t in ((A + 1 : ℕ) : ℝ)..(M : ℝ), t ^ k / Real.log t) + f M := by
      have hsplit : Finset.Ioc A M = insert M (Finset.Ico (A + 1) M) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; lia
      have hni : M ∉ Finset.Ico (A + 1) M := by simp only [Finset.mem_Ico]; lia
      rw [hsplit, Finset.sum_insert hni, add_comm]
      refine add_le_add ?_ le_rfl
      have hstep : ∀ m ∈ Finset.Ico (A + 1) M,
          f m ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), t ^ k / Real.log t := by
        intro m hm
        simp only [Finset.mem_Ico] at hm
        have hmA : (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show A ≤ m by lia)
        have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hmono := intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
          (intervalIntegrable_pow_div_log k (hA_ge_e1.trans hmA) hle) fun t ht =>
          pow_div_log_mono hk (hA_ge_e1.trans hmA) ht.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        rw [hsub1, one_mul] at hmono; exact hmono
      rw [← sum_Ico_integral_eq _ (A + 1) M (by lia) (fun n hn _ =>
        intervalIntegrable_pow_div_log k (hA_ge_e1.trans (Nat.cast_le.mpr (by lia))) (by push_cast; linarith))]
      exact Finset.sum_le_sum hstep
    have hfM_le_fX : f M ≤ fX := by
      have hM_ge : Real.exp 1 ≤ (M : ℝ) := hA_ge_e1.trans (Nat.cast_le.mpr hAM_le)
      simpa [f, fX, X, Real.log_exp] using pow_div_log_mono hk hM_ge hM_le_X
    have he8_le_A1 : Real.exp 8 ≤ ((A + 1 : ℕ) : ℝ) := by push_cast; exact he8_lt_A1.le
    have hA1_le_M : ((A + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show A + 1 ≤ M by lia)
    have hint_A1_M_le : (∫ t in ((A + 1 : ℕ) : ℝ)..(M : ℝ), t ^ k / Real.log t) ≤
        ∫ t in Real.exp 8..X, t ^ k / Real.log t := by
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_pow_div_log k (hA_ge_e1.trans hA_le_e8) he8_le_A1)
        (intervalIntegrable_pow_div_log k (hA_ge_e1.trans (hA_le_e8.trans he8_le_A1)) hA1_le_M)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_pow_div_log k (hA_ge_e1.trans hA_le_e8) (he8_le_A1.trans hA1_le_M))
        (intervalIntegrable_pow_div_log k (hA_ge_e1.trans (hA_le_e8.trans (he8_le_A1.trans hA1_le_M))) hM_le_X)
      have hnn1 : 0 ≤ ∫ t in Real.exp 8..((A + 1 : ℕ) : ℝ), t ^ k / Real.log t :=
        intervalIntegral.integral_nonneg he8_le_A1 fun t ht =>
          div_nonneg (pow_nonneg (lt_of_lt_of_le (Real.exp_pos 8) ht.1).le k)
            (Real.log_nonneg (by linarith [exp_8_bounds.1, ht.1]))
      have hnn2 : 0 ≤ ∫ t in (M : ℝ)..X, t ^ k / Real.log t :=
        intervalIntegral.integral_nonneg hM_le_X fun t ht =>
          div_nonneg (pow_nonneg (lt_of_lt_of_le (Real.exp_pos 8) (he8_le_A1.trans (hA1_le_M.trans ht.1))).le k)
            (Real.log_nonneg (by linarith [exp_8_bounds.1, he8_le_A1, hA1_le_M, ht.1]))
      linarith
    have hint_A_M_ge : (∫ t in Real.exp 8..X, t ^ k / Real.log t) - fX ≤
        ∫ t in (A : ℝ)..(M : ℝ), t ^ k / Real.log t := by
      have he8_M : Real.exp 8 ≤ (M : ℝ) := he8_le_A1.trans hA1_le_M
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_pow_div_log k hA_ge_e1 hA_le_e8)
        (intervalIntegrable_pow_div_log k (hA_ge_e1.trans hA_le_e8) he8_M)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_pow_div_log k (hA_ge_e1.trans hA_le_e8) he8_M)
        (intervalIntegrable_pow_div_log k (hA_ge_e1.trans (hA_le_e8.trans he8_M)) hM_le_X)
      have hnn1 : 0 ≤ ∫ t in (A : ℝ)..Real.exp 8, t ^ k / Real.log t :=
        intervalIntegral.integral_nonneg hA_le_e8 fun t ht =>
          div_nonneg (pow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) (hA_ge_e1.trans ht.1)).le k)
            (Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ), hA_ge_e1, ht.1]))
      have htail : (∫ t in (M : ℝ)..X, t ^ k / Real.log t) ≤ fX := by
        have hmono := intervalIntegral.integral_mono_on hM_le_X
          (intervalIntegrable_pow_div_log k (hA_ge_e1.trans (hA_le_e8.trans he8_M)) hM_le_X)
          (continuous_const.intervalIntegrable _ _) fun t ht => by
            simpa [fX, X, Real.log_exp] using
              pow_div_log_mono hk (hA_ge_e1.trans (hA_le_e8.trans (he8_M.trans ht.1))) ht.2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        exact hmono.trans (by nlinarith)
      linarith
    have herr_sum_le :
        |(S (M : ℝ) - (M : ℝ)) * f M| +
        |∑ m ∈ Finset.Ico (A + 1) M, (S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m)| ≤ E_err := by
      have hM_2980 : (2980 : ℝ) ≤ (M : ℝ) := by
        have : A ≤ M := hAM_le; rw [hA_eq] at this; exact_mod_cast this
      have hSM := hS (M : ℝ) hM_2980 hM_le_X
      have hM_term : |(S (M : ℝ) - (M : ℝ)) * f M| ≤ (199 / 5000 : ℝ) * X ^ ((k : ℝ) + 1 / 2) * r := by
        rw [abs_mul]
        have hfM_nn : 0 ≤ f M := div_nonneg (pow_nonneg (Nat.cast_nonneg M) k) (Real.log_nonneg (by linarith))
        rw [abs_of_nonneg hfM_nn]
        have h1 := mul_le_mul_of_nonneg_right hSM hfM_nn
        have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
        have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
        have hsimp : ((199 / 5000 : ℝ) * Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2) * f M =
            (199 / 5000 : ℝ) * ((M : ℝ) ^ ((k : ℝ) + 1 / 2) * Real.log (M : ℝ)) := by
          dsimp [f]
          have hp : Real.sqrt (M : ℝ) * (M : ℝ) ^ k = (M : ℝ) ^ ((k : ℝ) + 1 / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hM_pos]; congr 1; ring
          rw [show (199 / 5000 : ℝ) * Real.sqrt (M : ℝ) * Real.log (M : ℝ) ^ 2 * ((M : ℝ) ^ k / Real.log (M : ℝ)) =
            (199 / 5000 : ℝ) * ((Real.sqrt (M : ℝ) * (M : ℝ) ^ k) * Real.log (M : ℝ)) by
              field_simp [hlogM_pos.ne'], hp]
        rw [hsimp] at h1
        have hmono_M : (M : ℝ) ^ ((k : ℝ) + 1 / 2) * Real.log (M : ℝ) ≤ X ^ ((k : ℝ) + 1 / 2) * r := by
          rw [← Real.log_exp r]
          exact mul_le_mul (Real.rpow_le_rpow hM_pos.le hM_le_X (by positivity))
            (Real.log_le_log hM_pos hM_le_X) hlogM_pos.le (Real.rpow_nonneg hX_pos.le _)
        have h2 := mul_le_mul_of_nonneg_left hmono_M (by norm_num : (0 : ℝ) ≤ 199 / 5000)
        linarith only [h1, h2]
      let gInt : ℝ → ℝ := fun t => Real.sqrt t * (Real.log t) ^ 2 *
        ((t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t))
      have hIco_le : |∑ m ∈ Finset.Ico (A + 1) M, (S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m)| ≤
          (199 / 5000 : ℝ) * ∫ t in Real.exp 8..X, gInt t := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hstep_m : ∀ m ∈ Finset.Ico (A + 1) M,
            |(S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m)| ≤
              (199 / 5000 : ℝ) * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), gInt t := by
          intro m hm
          simp only [Finset.mem_Ico] at hm
          have hm_ge_e8 : Real.exp 8 ≤ (m : ℝ) := he8_le_A1.trans (Nat.cast_le.mpr hm.1)
          have hm_ge_e1 : Real.exp 1 ≤ (m : ℝ) := hA_ge_e1.trans (hA_le_e8.trans hm_ge_e8)
          have hm_2980 : (2980 : ℝ) ≤ (m : ℝ) := by linarith [exp_8_bounds.1]
          have hm_le_X : (m : ℝ) ≤ X := (Nat.cast_le.mpr hm.2.le).trans hM_le_X
          have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
          have hle1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hfm_mono : 0 ≤ f (m + 1) - f m := sub_nonneg.mpr (pow_div_log_mono hk hm_ge_e1 hle1)
          rw [abs_mul, abs_of_nonneg hfm_mono]
          have hSm := hS (m : ℝ) hm_2980 hm_le_X
          have hdiff_eq : f (m + 1) - f m = ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ),
              (t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t) := by
            have hintD := intervalIntegrable_pow_div_log_deriv k hm_ge_e1 hle1
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun t : ℝ => t ^ k / Real.log t)
              (f' := fun t : ℝ => (t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t))
              (fun t ht => by rw [Set.uIcc_of_le hle1] at ht; exact hasDerivAt_pow_div_log hk (hm_ge_e1.trans ht.1))
              hintD
            exact hftc.symm
          have h1 : |S (m : ℝ) - (m : ℝ)| * (f (m + 1) - f m) ≤
              (199 / 5000 : ℝ) * ((Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2) * (f (m + 1) - f m)) := by nlinarith
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          rw [hdiff_eq, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hle1
            ((intervalIntegrable_pow_div_log_deriv k hm_ge_e1 hle1).const_mul _)
            (intervalIntegrable_err_integrand k hm_ge_e1 hle1) fun t ht => ?_
          have ht0 : 0 < t := lt_of_lt_of_le hm_pos ht.1
          have hlog8 : 8 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr (hm_ge_e8.trans ht.1)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hinv : 1 / Real.log t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hder_nn : 0 ≤ (t ^ (k - 1) / Real.log t) * ((k : ℝ) - 1 / Real.log t) :=
            mul_nonneg (div_nonneg (pow_nonneg ht0.le _) (by linarith)) (by linarith)
          have hg_mono : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤ Real.sqrt t * (Real.log t) ^ 2 :=
            mul_le_mul (Real.sqrt_le_sqrt ht.1)
              (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log hm_pos ht.1) 2)
              (sq_nonneg _) (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right hg_mono hder_nn
        refine (Finset.sum_le_sum hstep_m).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [sum_Ico_integral_eq gInt (A + 1) M (by lia) (fun n hn _ =>
          intervalIntegrable_err_integrand k (hA_ge_e1.trans (Nat.cast_le.mpr (by lia))) (by push_cast; linarith))]
        have hgnn : ∀ a b : ℝ, Real.exp 8 ≤ a → a ≤ b → 0 ≤ ∫ t in a..b, gInt t := by
          intro a b ha hab
          refine intervalIntegral.integral_nonneg hab fun t ht => ?_
          have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 8) (ha.trans ht.1)
          have hlog8 : 8 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr (ha.trans ht.1)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hinv : 1 / Real.log t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
            (mul_nonneg (div_nonneg (pow_nonneg ht0.le _) (by linarith)) (by linarith))
        have hs1 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_err_integrand k (hA_ge_e1.trans hA_le_e8) he8_le_A1)
          (intervalIntegrable_err_integrand k (hA_ge_e1.trans (hA_le_e8.trans he8_le_A1)) hA1_le_M)
        have hs2 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_err_integrand k (hA_ge_e1.trans hA_le_e8) (he8_le_A1.trans hA1_le_M))
          (intervalIntegrable_err_integrand k (hA_ge_e1.trans (hA_le_e8.trans (he8_le_A1.trans hA1_le_M))) hM_le_X)
        linarith [hgnn _ _ le_rfl he8_le_A1, hgnn _ _ (he8_le_A1.trans hA1_le_M) hM_le_X]
      have hint_err := integral_err_le hk le_rfl hX_ge8
      rw [Real.log_exp] at hint_err
      have hcomb : (199 / 5000 : ℝ) * X ^ ((k : ℝ) + 1 / 2) * r +
          (199 / 5000 : ℝ) * (X ^ ((k : ℝ) + 1 / 2) *
            (((2 * k : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) * r -
              ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2))) = E_err := by
        dsimp [E_err]
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]; ring
      have hIco' : |(∑ m ∈ Finset.Ico (A + 1) M, (S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m))| ≤
          (199 / 5000 : ℝ) * (X ^ ((k : ℝ) + 1 / 2) *
            (((2 * k : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) * r -
              ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2))) :=
        hIco_le.trans (mul_le_mul_of_nonneg_left hint_err (by norm_num))
      linarith only [hM_term, hIco', hcomb]
    have hbdyA : |(S (A : ℝ) - (A : ℝ)) * f (A + 1)| ≤ bdyA := by
      have hSA := hS (A : ℝ) (by rw [hA_eq]; norm_num) (hA_le_e8.trans hX_ge8)
      have hA_val : (A : ℝ) = 2980 := by rw [hA_eq]; norm_num
      have hA1_val : ((A + 1 : ℕ) : ℝ) = 2981 := by rw [hA_eq]; norm_num
      rw [hA_val] at hSA
      dsimp [f, bdyA, q]
      rw [hA_val, hA1_val]
      exact abel_bdyA_le hk12 hSA
    have hF8_nn : 0 ≤ Real.exp (q * 8) * nppMainHi k 8 := by unfold nppMainHi; positivity
    have hT_abs1 : -(E_err + bdyA) ≤
        (S (M : ℝ) - (M : ℝ)) * f M - (S (A : ℝ) - (A : ℝ)) * f (A + 1) -
          ∑ m ∈ Finset.Ico (A + 1) M, (S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m) := by
      have h1 := neg_abs_le ((S (M : ℝ) - (M : ℝ)) * f M)
      have h2 := le_abs_self ((S (A : ℝ) - (A : ℝ)) * f (A + 1))
      have h3 := le_abs_self (∑ m ∈ Finset.Ico (A + 1) M, (S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m))
      linarith only [h1, h2, h3, herr_sum_le, hbdyA]
    have hT_abs2 : (S (M : ℝ) - (M : ℝ)) * f M - (S (A : ℝ) - (A : ℝ)) * f (A + 1) -
          ∑ m ∈ Finset.Ico (A + 1) M, (S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m) ≤
        E_err + bdyA := by
      have h1 := le_abs_self ((S (M : ℝ) - (M : ℝ)) * f M)
      have h2 := neg_abs_le ((S (A : ℝ) - (A : ℝ)) * f (A + 1))
      have h3 := neg_abs_le (∑ m ∈ Finset.Ico (A + 1) M, (S (m : ℝ) - (m : ℝ)) * (f (m + 1) - f m))
      linarith only [h1, h2, h3, herr_sum_le, hbdyA]
    have hG_eq : Real.exp (q * r) * nppMainLo k r - Real.exp (q * 8) * nppMainLo k 8 ≤
        ∫ t in Real.exp 8..X, t ^ k / Real.log t := by rw [hf_eq]; exact hint_bds.1
    have hF_eq : (∫ t in Real.exp 8..X, t ^ k / Real.log t) ≤
        Real.exp (q * r) * nppMainHi k r - Real.exp (q * 8) * nppMainHi k 8 := by rw [hf_eq]; exact hint_bds.2
    rw [hT_eq]
    constructor
    · linarith only [hsum_ge_int, hint_A_M_ge, hT_abs1, hG_eq]
    · linarith only [hsum_le_int, hfM_le_fX, hint_A1_M_le, hT_abs2, hF_eq, hF8_nn]
  · have hEq : M = A := by lia
    have hT0 : T = 0 := by dsimp [T]; rw [hEq, Finset.Ioc_self, Finset.sum_empty]
    rw [hT0]
    have hE_nn : 0 ≤ E_err := by
      dsimp [E_err]
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 : ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤
          (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r := by
        rw [div_le_iff₀ (sq_pos_of_ne_zero hne)]
        have : (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r * ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
            ((4 * k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * r := by field_simp [hne]
        rw [this]; push_cast; have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; have hmul : 2 * (k : ℝ) + 1 ≤ (4 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by nlinarith only [hk0]
        nlinarith only [hr, hmul, hk0]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hX_pos.le _)) (by linarith)
    have hbdy_nn : 0 ≤ bdyA := by dsimp [bdyA]; positivity
    have hF_nn : 0 ≤ Real.exp (q * r) * nppMainHi k r := by unfold nppMainHi; positivity
    have hint_le_fX : (∫ t in Real.exp 8..X, t ^ k / Real.log t) ≤ fX := by
      have hA1 : X < (A : ℝ) + 1 := by rw [← hEq]; exact hX_lt_M1
      have hmono := intervalIntegral.integral_mono_on hX_ge8
        (intervalIntegrable_pow_div_log k (hA_ge_e1.trans hA_le_e8) hX_ge8)
        (continuous_const.intervalIntegrable _ _) fun t ht => by
          simpa [fX, X, Real.log_exp] using
            pow_div_log_mono hk ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 8)).trans ht.1) ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hdx : X - Real.exp 8 ≤ 1 := by linarith only [hA_le_e8, hA1]
      exact hmono.trans (by nlinarith only [hdx, hfX_pos])
    have hG_eq : Real.exp (q * r) * nppMainLo k r - Real.exp (q * 8) * nppMainLo k 8 ≤
        ∫ t in Real.exp 8..X, t ^ k / Real.log t := by rw [hf_eq]; exact hint_bds.1
    constructor
    · linarith only [hE_nn, hbdy_nn, hint_le_fX, hG_eq]
    · linarith only [hE_nn, hbdy_nn, hF_nn, hfX_pos]

/-- Tight upper bound for `normPrimePowerReal k r` (`1 ≤ k ≤ 12`, `r ≥ 8`). -/
theorem normPrimePowerReal_upper_tight (hGRH : CitedPremises.UpstreamGRHPremise)
    {k : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) {r : ℝ} (hr : 8 ≤ r) :
    normPrimePowerReal k r ≤ nppMainHi k r + nppErrTight k r := by
  set A := Nat.floor (Real.exp 8)
  set M := Nat.floor (Real.exp r)
  set X := Real.exp r
  set q : ℝ := ((k + 1 : ℕ) : ℝ)
  have hA_eq : A = 2980 := by
    dsimp [A]; rw [Nat.floor_eq_iff (Real.exp_pos 8).le]; push_cast
    exact ⟨by linarith [exp_8_bounds.1], by linarith [exp_8_bounds.2]⟩
  have hAM_le : A ≤ M := Nat.floor_mono (Real.exp_le_exp.mpr hr)
  -- Split `Icc 2 M` into `Icc 2 A` + `Ioc A M`
  have hsplit_sum :
      (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (p : ℝ) ^ k) =
      (∑ p ∈ (Finset.Icc 2 A).filter Nat.Prime, (p : ℝ) ^ k) +
      (∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) ^ k) := by
    rw [← Finset.sum_union]
    · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨h2, hM⟩, hp⟩
        by_cases hA : p ≤ A
        · exact Or.inl ⟨⟨h2, hA⟩, hp⟩
        · exact Or.inr ⟨⟨by lia, hM⟩, hp⟩
      · rintro (⟨⟨h2, hA⟩, hp⟩ | ⟨⟨hA, hM⟩, hp⟩)
        · exact ⟨⟨h2, hA.trans hAM_le⟩, hp⟩
        · exact ⟨⟨by lia, hM⟩, hp⟩
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; lia
  -- Small primes `≤ A`: `∑_{p ≤ A} p^k ≤ (501/1000) * exp(q * 8)`
  have hsmall : (∑ p ∈ (Finset.Icc 2 A).filter Nat.Prime, (p : ℝ) ^ k) ≤
      (501 / 1000 : ℝ) * Real.exp (q * 8) := by
    have hsub : (Finset.Icc 2 A).filter Nat.Prime ⊆ Finset.Icc 1 A := fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; lia
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ) ^ k) hsub fun p _ _ => pow_nonneg (Nat.cast_nonneg p) k
    have h2 := h1.trans (sum_pow_le_integral_add k A)
    have hA_le : (A : ℝ) ≤ Real.exp 8 := Nat.floor_le (Real.exp_pos 8).le
    have hAq : (A : ℝ) ^ (k + 1) ≤ Real.exp (q * 8) := by
      have hpow : (Real.exp 8) ^ (k + 1) = Real.exp (q * 8) := by
        dsimp [q]; rw [← Real.exp_nat_mul]
      rw [← hpow]; exact pow_le_pow_left₀ (Nat.cast_nonneg A) hA_le (k + 1)
    have hAk : (A : ℝ) ^ k ≤ Real.exp (q * 8) / 2980 := by
      rw [le_div_iff₀ (by norm_num)]
      have h2980 : (2980 : ℝ) * (A : ℝ) ^ k = (A : ℝ) ^ (k + 1) := by
        rw [hA_eq, pow_succ']; norm_num
      linarith
    have hq2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by lia)
    have hdiv2 : (A : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (q * 8) / 2 :=
      div_le_div₀ (Real.exp_pos _).le hAq (by norm_num) hq2
    linarith [Real.exp_pos (q * 8)]
  -- Large primes `∈ Ioc A M`: bounded by `swChebS` Abel sum!
  have hlarge : (∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) ^ k) ≤
      ∑ m ∈ Finset.Ioc A M, (swChebS (m : ℝ) - swChebS ((m - 1 : ℕ) : ℝ)) *
        ((m : ℝ) ^ k / Real.log (m : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Finset.mem_Ioc] at hm
    have hm2 : 2 ≤ m := by lia
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by lia))
    have hstep := swChebS_step_ge_prime m (by lia)
    have hfn : 0 ≤ (m : ℝ) ^ k / Real.log (m : ℝ) := div_nonneg (pow_nonneg (Nat.cast_nonneg m) k) hlog_pos.le
    have hmul := mul_le_mul_of_nonneg_right hstep hfn
    split_ifs at hmul ⊢ with hp
    · rw [mul_div_cancel₀ _ hlog_pos.ne'] at hmul; exact hmul
    · simpa using hmul
  have hsand := (abel_prime_pow_sandwich hk1 hk12 hr swChebS (fun t ht _ => abs_swChebS_sub_le hGRH ht)).2
  -- Divide by `exp(q * r)` and verify `fX + E_err` fits inside `((4k+1)/(25(2k+1))) * r * exp(-r/2)`!
  unfold normPrimePowerReal nppErrTight
  rw [div_le_iff₀ (Real.exp_pos _)]
  have hqr_eq : Real.exp (q * 8) = Real.exp (q * r) * Real.exp (-(q * (r - 8))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hXhalf : X ^ ((k : ℝ) + 1 / 2) = Real.exp (q * r) * Real.exp (-r / 2) := by
    dsimp [X, q]; rw [← Real.exp_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hfX_eq : X ^ k / r = Real.exp (q * r) * Real.exp (-r / 2) * (Real.exp (-r / 2) / r) := by
    dsimp [X, q]; rw [← Real.exp_nat_mul]
    have : Real.exp ((((k + 1 : ℕ) : ℝ)) * r) * Real.exp (-r / 2) * Real.exp (-r / 2) = Real.exp ((k : ℝ) * r) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    rw [mul_div_assoc', this]
  -- Check `fX_coeff ≤ slack_coeff` for all `1 ≤ k ≤ 12`, `r ≥ 8`:
  have hslack : Real.exp (-r / 2) / r ≤
      (1 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r +
      (199 / 5000 : ℝ) * (((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
    have h1 : Real.exp (-r / 2) / r ≤ (184 / 10000 : ℝ) / 8 := by
      have hexp : Real.exp (-r / 2) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      exact div_le_div₀ (by norm_num) (hexp.trans exp_neg_4_le) (by norm_num) hr
    have h2 : (1 / 5000 : ℝ) * (8 : ℝ) ≤
        (1 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r := by
      have hrat : (1 : ℝ) ≤ ((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
        rw [one_le_div (by positivity)]; push_cast; linarith
      nlinarith
    have h3 : (199 / 5000 : ℝ) * (1 / 10 : ℝ) ≤
        (199 / 5000 : ℝ) * (((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
      have hrat : (1 / 10 : ℝ) ≤ ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hkR : (k : ℝ) ≤ 12 := by exact_mod_cast hk12
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        push_cast; nlinarith
      nlinarith
    linarith
  have hmain_comb :
      X ^ k / r +
      (199 / 5000 : ℝ) * X ^ ((k : ℝ) + 1 / 2) *
        ((((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r -
          ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) ≤
      Real.exp (q * r) * ((((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * r * Real.exp (-r / 2)) := by
    rw [hfX_eq, hXhalf]
    have hfrac : (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) =
        (200 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity]; ring
    rw [hfrac]
    have hpos : 0 ≤ Real.exp (q * r) * Real.exp (-r / 2) := by positivity
    nlinarith
  have he8_comb : (501 / 1000 : ℝ) * Real.exp (q * 8) + (6 / 1000 : ℝ) * Real.exp (q * 8) ≤
      Real.exp (q * r) * ((3 / 5 : ℝ) * Real.exp (-(q * (r - 8)))) := by
    rw [hqr_eq]; nlinarith [Real.exp_pos (q * r), Real.exp_pos (-(q * (r - 8)))]
  linarith

/-- Non-prime-power excess bound for `r ≥ 19` and `1 ≤ k ≤ 6`. -/
private lemma prime_power_excess_num_check {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (1 / 10000 : ℝ) +
    (1 / 2 : ℝ) * (nppMainHi (2 * k) (19 / 2) +
      (2 / 25 : ℝ) * (19 / 2 : ℝ) * (87 / 10000 : ℝ) +
      (3 / 5 : ℝ) * (2232 / 10000 : ℝ) ^ (2 * k + 1)) +
    (1 / 3 : ℝ) * ((422 / 10000 : ℝ) / ((3 * k + 1 : ℕ) : ℝ) + (75 / 1000000 : ℝ)) +
    (1 / 4 : ℝ) * ((87 / 10000 : ℝ) / ((4 * k + 1 : ℕ) : ℝ) + (75 / 1000000 : ℝ)) +
    (3 / 10 : ℝ) * ((19 * (34 / 10000 : ℝ)) / ((5 * k + 1 : ℕ) : ℝ) + 19 * (75 / 1000000 : ℝ)) ≤
    (1 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * 19 +
    (199 / 5000 : ℝ) * (((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) -
    (75 / 1000000 : ℝ) / 19 := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by lia
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold nppMainHi; norm_num)

private lemma prime_power_excess_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) {r : ℝ} (hr : 19 ≤ r) :
    let A := Nat.floor (Real.exp 8)
    let M := Nat.floor (Real.exp r)
    let q : ℝ := ((k + 1 : ℕ) : ℝ)
    (∑ m ∈ Finset.Ioc A M,
        ((swChebS (m : ℝ) - swChebS ((m - 1 : ℕ) : ℝ)) - (if m.Prime then Real.log (m : ℝ) else 0)) *
          ((m : ℝ) ^ k / Real.log (m : ℝ))) ≤
      Real.exp (q * r) * Real.exp (-r / 2) *
        ((1 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r +
         (199 / 5000 : ℝ) * (((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) -
         Real.exp (-r / 2) / r) := by
  intro A M q
  set X := Real.exp r
  have hX_pos : 0 < X := Real.exp_pos r
  have hX_ge19 : Real.exp 19 ≤ X := Real.exp_le_exp.mpr hr
  have hA_eq : A = 2980 := by
    dsimp [A]; rw [Nat.floor_eq_iff (Real.exp_pos 8).le]; push_cast
    exact ⟨by linarith [exp_8_bounds.1], by linarith [exp_8_bounds.2]⟩
  -- Step 1: Bound by seam term at `m = 10^6` + sum over all prime powers `p^j` (`j ≥ 2`) in `(0, M]`
  have hstep1 :
      (∑ m ∈ Finset.Ioc A M,
          ((swChebS (m : ℝ) - swChebS ((m - 1 : ℕ) : ℝ)) - (if m.Prime then Real.log (m : ℝ) else 0)) *
            ((m : ℝ) ^ k / Real.log (m : ℝ))) ≤
      ((5 / 2 : ℝ) * 1000 * ((1000000 : ℝ) ^ k / Real.log (1000000 : ℝ))) +
      ∑ m ∈ (Finset.Ioc 0 M).filter (fun m => IsPrimePow m ∧ ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m * ((m : ℝ) ^ k / Real.log (m : ℝ)) := by
    have hpt : ∀ m ∈ Finset.Ioc A M,
        ((swChebS (m : ℝ) - swChebS ((m - 1 : ℕ) : ℝ)) - (if m.Prime then Real.log (m : ℝ) else 0)) *
          ((m : ℝ) ^ k / Real.log (m : ℝ)) ≤
        (if m = 1000000 then (5 / 2 : ℝ) * 1000 * ((1000000 : ℝ) ^ k / Real.log (1000000 : ℝ)) else 0) +
        (if ¬ m.Prime then ArithmeticFunction.vonMangoldt m * ((m : ℝ) ^ k / Real.log (m : ℝ)) else 0) := by
      intro m hm
      simp only [Finset.mem_Ioc] at hm
      have hm2 : 2 ≤ m := by lia
      have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by lia))
      have hfn : 0 ≤ (m : ℝ) ^ k / Real.log (m : ℝ) := div_nonneg (pow_nonneg (Nat.cast_nonneg m) k) hlog_pos.le
      have hle := mul_le_mul_of_nonneg_right (swChebS_step_sub_prime_le m (by lia)) hfn
      refine hle.trans (le_of_eq ?_)
      rw [add_mul]
      congr 1
      · split_ifs with h10
        · subst h10; norm_num
        · ring
      · split_ifs <;> ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · positivity
    · rw [← Finset.sum_filter]
      have hsub : (Finset.Ioc A M).filter (fun m => ¬ m.Prime) ⊆ (Finset.Ioc 0 M).filter (fun m => ¬ m.Prime) := by
        intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢; exact ⟨⟨by lia, hm.1.2⟩, hm.2⟩
      have h1 : (∑ m ∈ (Finset.Ioc A M).filter (fun m => ¬ m.Prime),
            ArithmeticFunction.vonMangoldt m * ((m : ℝ) ^ k / Real.log (m : ℝ))) ≤
          ∑ m ∈ (Finset.Ioc 0 M).filter (fun m => ¬ m.Prime),
            ArithmeticFunction.vonMangoldt m * ((m : ℝ) ^ k / Real.log (m : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
        by_cases hm1 : m = 1
        · subst hm1; simp [ArithmeticFunction.vonMangoldt_apply_one]
        · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (div_nonneg (pow_nonneg (Nat.cast_nonneg m) k) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by lia))))
      refine h1.trans (le_of_eq ?_)
      symm
      refine Finset.sum_subset (fun m hm => by simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2⟩) ?_
      intro m hm hnot
      simp only [Finset.mem_filter] at hm hnot
      have hnp : ¬ IsPrimePow m := fun h => hnot ⟨hm.1, h, hm.2⟩
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_mul]
  -- Step 2: Rewrite prime-power sum via `Chebyshev.sum_PrimePow_eq_sum_sum` for `j ∈ Icc 2 ⌊r / log 2⌋`!
  set J := Nat.floor (r / Real.log 2)
  have hpp_eq :
      (∑ m ∈ (Finset.Ioc 0 M).filter (fun m => IsPrimePow m ∧ ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m * ((m : ℝ) ^ k / Real.log (m : ℝ))) =
      ∑ j ∈ Finset.Icc 2 J,
        (∑ p ∈ (Finset.Ioc 0 (Nat.floor (X ^ ((1 : ℝ) / (j : ℕ))))).filter Nat.Prime,
          (p : ℝ) ^ (j * k)) / (j : ℝ) := by
    let g : ℕ → ℝ := fun m => if m.Prime then 0 else ArithmeticFunction.vonMangoldt m * ((m : ℝ) ^ k / Real.log (m : ℝ))
    have hLHS : (∑ m ∈ (Finset.Ioc 0 M).filter (fun m => IsPrimePow m ∧ ¬ m.Prime),
          ArithmeticFunction.vonMangoldt m * ((m : ℝ) ^ k / Real.log (m : ℝ))) =
        ∑ m ∈ (Finset.Ioc 0 M).filter IsPrimePow, g m := by
      have h1 : (Finset.Ioc 0 M).filter (fun m => IsPrimePow m ∧ ¬ m.Prime) =
          ((Finset.Ioc 0 M).filter IsPrimePow).filter (fun m => ¬ m.Prime) := by
        ext m; simp [and_assoc]
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [g]; split_ifs <;> rfl
    rw [hLHS]
    have hsp := Chebyshev.sum_PrimePow_eq_sum_sum g hX_pos.le
    rw [Real.log_exp] at hsp
    change (∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter IsPrimePow, g m) = _
    rw [hsp]
    have hJ2 : 2 ≤ J := by
      dsimp [J]; rw [Nat.le_floor_iff (div_nonneg (by linarith) (Real.log_pos (by norm_num)).le)]
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]; push_cast; nlinarith [log_2_bounds.2]
    have hIcc1 : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hIcc1, Finset.sum_insert (by simp)]
    have hj1 : ∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / (1 : ℕ))⌋₊).filter Nat.Prime, g (p ^ 1) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      simp [g, hp.2]
    rw [hj1, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    have hnp : ¬ (p ^ j).Prime := Nat.Prime.not_prime_pow (by lia)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.2.one_lt)
    have hlam : ArithmeticFunction.vonMangoldt (p ^ j) = Real.log (p : ℝ) :=
      ArithmeticFunction.vonMangoldt_apply_pow (by lia) |>.trans (ArithmeticFunction.vonMangoldt_apply_prime hp.2)
    simp only [g, hnp, ↓reduceIte, hlam, Nat.cast_pow, Real.log_pow]
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    rw [← pow_mul]; field_simp [hlogp_pos.ne', hj0]
  -- Step 3: Split `j = 2`, `j = 3`, `j = 4`, and `j ≥ 5`!
  have hJ5 : 5 ≤ J := by
    dsimp [J]; rw [Nat.le_floor_iff (div_nonneg (by linarith) (Real.log_pos (by norm_num)).le)]
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]; push_cast; nlinarith [log_2_bounds.2]
  have hIcc_split : Finset.Icc 2 J = insert 2 (insert 3 (insert 4 (Finset.Icc 5 J))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  -- Common scale factor `B = exp(q * r) * exp(-r/2)`
  set B := Real.exp (q * r) * Real.exp (-r / 2)
  have hB_pos : 0 < B := by positivity
  -- Helper: `∑_{p ≤ X^(1/j)} p^(j*k) / j ≤ B * (1/j) * (exp(-(1/2 - 1/j)*r)/(j*k+1) + exp(-r/2))`
  have hge3_bound : ∀ j : ℕ, 3 ≤ j →
      (∑ p ∈ (Finset.Ioc 0 (Nat.floor (X ^ ((1 : ℝ) / (j : ℕ))))).filter Nat.Prime,
          (p : ℝ) ^ (j * k)) / (j : ℝ) ≤
        B * ((1 / (j : ℝ)) * (Real.exp (-((1 / 2 - 1 / (j : ℝ)) * r)) / ((j * k + 1 : ℕ) : ℝ) +
          Real.exp (-r / 2))) := by
    intro j hj
    set Y := X ^ ((1 : ℝ) / (j : ℕ))
    have hY_pos : 0 < Y := Real.rpow_pos_of_pos hX_pos _
    have hsub : (Finset.Ioc 0 (Nat.floor Y)).filter Nat.Prime ⊆ Finset.Icc 1 (Nat.floor Y) := by
      intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢; lia
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ) ^ (j * k)) hsub fun p _ _ => pow_nonneg (Nat.cast_nonneg p) _).trans
      (sum_pow_le_integral_add (j * k) (Nat.floor Y))
    have hfl : (Nat.floor Y : ℝ) ≤ Y := Nat.floor_le hY_pos.le
    have h2 : (Nat.floor Y : ℝ) ^ (j * k + 1) / ((j * k + 1 : ℕ) : ℝ) + (Nat.floor Y : ℝ) ^ (j * k) ≤
        Y ^ (j * k + 1) / ((j * k + 1 : ℕ) : ℝ) + Y ^ (j * k) :=
      add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hfl _) (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hfl _)
    have hYj : Y = Real.exp (r / (j : ℝ)) := by
      dsimp [Y, X]; rw [Real.rpow_def_of_pos hX_pos, Real.log_exp]; ring_nf
    have hpow1 : Y ^ (j * k + 1) = B * Real.exp (-((1 / 2 - 1 / (j : ℝ)) * r)) := by
      rw [hYj, ← Real.exp_nat_mul]; dsimp [B, q]; rw [← Real.exp_add, ← Real.exp_add]
      congr 1; have hj0 : (j : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hj0]; ring
    have hpow2 : Y ^ (j * k) = B * Real.exp (-r / 2) := by
      rw [hYj, ← Real.exp_nat_mul]; dsimp [B, q]; rw [← Real.exp_add, ← Real.exp_add]
      congr 1; have hj0 : (j : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hj0]; ring
    have h3 := (h1.trans h2)
    rw [hpow1, hpow2] at h3
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    calc (∑ p ∈ (Finset.Ioc 0 ⌊Y⌋₊).filter Nat.Prime, (p : ℝ) ^ (j * k)) / (j : ℝ)
        ≤ (B * Real.exp (-((1 / 2 - 1 / (j : ℝ)) * r)) / ((j * k + 1 : ℕ) : ℝ) + B * Real.exp (-r / 2)) / (j : ℝ) :=
          div_le_div_of_nonneg_right h3 hj_pos.le
      _ = B * ((1 / (j : ℝ)) * (Real.exp (-((1 / 2 - 1 / (j : ℝ)) * r)) / ((j * k + 1 : ℕ) : ℝ) +
            Real.exp (-r / 2))) := by ring
  -- Term `j = 2`: apply `normPrimePowerReal_upper_tight` at `(2 * k, r / 2)`!
  have hj2_bound :
      (∑ p ∈ (Finset.Ioc 0 (Nat.floor (X ^ ((1 : ℝ) / (2 : ℕ))))).filter Nat.Prime,
          (p : ℝ) ^ (2 * k)) / (2 : ℕ) ≤
        B * ((1 / 2 : ℝ) * (nppMainHi (2 * k) (r / 2) + nppErrTight (2 * k) (r / 2))) := by
    have hX2 : X ^ ((1 : ℝ) / (2 : ℕ)) = Real.exp (r / 2) := by
      dsimp [X]; rw [Real.rpow_def_of_pos hX_pos, Real.log_exp]; ring_nf
    have hsub : (Finset.Ioc 0 (Nat.floor (Real.exp (r / 2)))).filter Nat.Prime ⊆
        (Finset.Icc 2 (Nat.floor (Real.exp (r / 2)))).filter Nat.Prime := fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.two_le, hp.1.2⟩, hp.2⟩
    rw [hX2]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ) ^ (2 * k)) hsub fun p _ _ => pow_nonneg (Nat.cast_nonneg p) _
    have hup := normPrimePowerReal_upper_tight hGRH (k := 2 * k) (by lia) (by lia) (r := r / 2) (by linarith)
    unfold normPrimePowerReal at hup
    rw [div_le_iff₀ (Real.exp_pos _)] at hup
    have hexp_eq : Real.exp (((2 * k + 1 : ℕ) : ℝ) * (r / 2)) = B := by
      dsimp [B, q]; rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp_eq] at hup
    have h2 : (∑ p ∈ (Finset.Ioc 0 ⌊Real.exp (r / 2)⌋₊).filter Nat.Prime, (p : ℝ) ^ (2 * k)) ≤
        (nppMainHi (2 * k) (r / 2) + nppErrTight (2 * k) (r / 2)) * B := h1.trans hup
    norm_num; linarith
  -- Bound `j = 2` coefficient at `r ≥ 19`
  have hj2_num : (1 / 2 : ℝ) * (nppMainHi (2 * k) (r / 2) + nppErrTight (2 * k) (r / 2)) ≤
      (1 / 2 : ℝ) * (nppMainHi (2 * k) (19 / 2) +
        (2 / 25 : ℝ) * (19 / 2 : ℝ) * (87 / 10000 : ℝ) +
        (3 / 5 : ℝ) * (2232 / 10000 : ℝ) ^ (2 * k + 1)) := by
    have hm : nppMainHi (2 * k) (r / 2) ≤ nppMainHi (2 * k) (19 / 2) := by
      unfold nppMainHi
      have hd1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * (19 / 2) := by positivity
      have hd_le : ((2 * k + 1 : ℕ) : ℝ) * (19 / 2) ≤ ((2 * k + 1 : ℕ) : ℝ) * (r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h1 : 1 / (((2 * k + 1 : ℕ) : ℝ) * (r / 2)) ≤ 1 / (((2 * k + 1 : ℕ) : ℝ) * (19 / 2)) :=
        one_div_le_one_div_of_le hd1 hd_le
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 := pow_le_pow_left₀ (by positivity) h1 3
      have h4 := pow_le_pow_left₀ (by positivity) h1 4
      simp only [div_pow, one_pow] at h2 h3 h4
      have h3' : 2 / (((2 * k + 1 : ℕ) : ℝ) * (r / 2)) ^ 3 ≤ 2 / (((2 * k + 1 : ℕ) : ℝ) * (19 / 2)) ^ 3 := by
        rw [show 2 / (((2 * k + 1 : ℕ) : ℝ) * (r / 2)) ^ 3 = 2 * (1 / (((2 * k + 1 : ℕ) : ℝ) * (r / 2)) ^ 3) by ring,
            show 2 / (((2 * k + 1 : ℕ) : ℝ) * (19 / 2)) ^ 3 = 2 * (1 / (((2 * k + 1 : ℕ) : ℝ) * (19 / 2)) ^ 3) by ring]; linarith
      have h4' : 8 / (((2 * k + 1 : ℕ) : ℝ) * (r / 2)) ^ 4 ≤ 8 / (((2 * k + 1 : ℕ) : ℝ) * (19 / 2)) ^ 4 := by
        rw [show 8 / (((2 * k + 1 : ℕ) : ℝ) * (r / 2)) ^ 4 = 8 * (1 / (((2 * k + 1 : ℕ) : ℝ) * (r / 2)) ^ 4) by ring,
            show 8 / (((2 * k + 1 : ℕ) : ℝ) * (19 / 2)) ^ 4 = 8 * (1 / (((2 * k + 1 : ℕ) : ℝ) * (19 / 2)) ^ 4) by ring]; linarith
      linarith
    have he1 : (((4 * (2 * k) + 1 : ℕ) : ℝ) / ((25 * (2 * (2 * k) + 1) : ℕ) : ℝ)) * (r / 2) *
        Real.exp (-(r / 2) / 2) ≤ (2 / 25 : ℝ) * (19 / 2 : ℝ) * (87 / 10000 : ℝ) := by
      have hfac : (((4 * (2 * k) + 1 : ℕ) : ℝ) / ((25 * (2 * (2 * k) + 1) : ℕ) : ℝ)) ≤ 2 / 25 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
      have hdec := mul_exp_neg_le_of_ge (r := r) (r0 := 19) (c := 1 / 4) (by norm_num) (by norm_num) hr
      have hexp_eq : -(r / 2) / 2 = -((1 / 4 : ℝ) * r) := by ring
      rw [hexp_eq]
      have h1 : (r / 2) * Real.exp (-((1 / 4 : ℝ) * r)) ≤ (19 / 2) * Real.exp (-(19 / 4 : ℝ)) := by
        have : -((1 / 4 : ℝ) * 19) = -(19 / 4 : ℝ) := by ring
        rw [this] at hdec; linarith
      have h2 : (19 / 2 : ℝ) * Real.exp (-(19 / 4 : ℝ)) ≤ (19 / 2 : ℝ) * (87 / 10000 : ℝ) :=
        mul_le_mul_of_nonneg_left exp_neg_quarter_19_le (by norm_num)
      calc (((4 * (2 * k) + 1 : ℕ) : ℝ) / ((25 * (2 * (2 * k) + 1) : ℕ) : ℝ)) * (r / 2) * Real.exp (-((1 / 4 : ℝ) * r))
          = (((4 * (2 * k) + 1 : ℕ) : ℝ) / ((25 * (2 * (2 * k) + 1) : ℕ) : ℝ)) * ((r / 2) * Real.exp (-((1 / 4 : ℝ) * r))) := by ring
        _ ≤ (2 / 25 : ℝ) * ((19 / 2 : ℝ) * (87 / 10000 : ℝ)) := mul_le_mul hfac (h1.trans h2) (by positivity) (by norm_num)
        _ = (2 / 25 : ℝ) * (19 / 2 : ℝ) * (87 / 10000 : ℝ) := by ring
    have he2 : Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (r / 2 - 8))) ≤ (2232 / 10000 : ℝ) ^ (2 * k + 1) := by
      have hle : Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (r / 2 - 8))) ≤
          Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (3 / 2 : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpow : Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (3 / 2 : ℝ))) = (Real.exp (-(3 / 2 : ℝ))) ^ (2 * k + 1) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow] at hle
      exact hle.trans (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_3halves_le _)
    unfold nppErrTight; nlinarith
  -- Bound `j = 3`, `j = 4`, `j ≥ 5`, seam, and `fX` at `r ≥ 19`
  have hj3_num : (1 / (3 : ℝ)) * (Real.exp (-((1 / 2 - 1 / (3 : ℝ)) * r)) / ((3 * k + 1 : ℕ) : ℝ) +
      Real.exp (-r / 2)) ≤ (1 / 3 : ℝ) * ((422 / 10000 : ℝ) / ((3 * k + 1 : ℕ) : ℝ) + (75 / 1000000 : ℝ)) := by
    have h1 : Real.exp (-((1 / 2 - 1 / (3 : ℝ)) * r)) ≤ 422 / 10000 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_sixth_19_le
    have h2 : Real.exp (-r / 2) ≤ 75 / 1000000 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_half_19_le
    exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right h1 (by positivity)) h2) (by norm_num)
  have hj4_num : (1 / (4 : ℝ)) * (Real.exp (-((1 / 2 - 1 / (4 : ℝ)) * r)) / ((4 * k + 1 : ℕ) : ℝ) +
      Real.exp (-r / 2)) ≤ (1 / 4 : ℝ) * ((87 / 10000 : ℝ) / ((4 * k + 1 : ℕ) : ℝ) + (75 / 1000000 : ℝ)) := by
    have h1 : Real.exp (-((1 / 2 - 1 / (4 : ℝ)) * r)) ≤ 87 / 10000 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_quarter_19_le
    have h2 : Real.exp (-r / 2) ≤ 75 / 1000000 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_half_19_le
    exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right h1 (by positivity)) h2) (by norm_num)
  have hj5_bound :
      (∑ j ∈ Finset.Icc 5 J,
        (∑ p ∈ (Finset.Ioc 0 (Nat.floor (X ^ ((1 : ℝ) / (j : ℕ))))).filter Nat.Prime,
          (p : ℝ) ^ (j * k)) / (j : ℝ)) ≤
      B * ((3 / 10 : ℝ) * ((19 * (34 / 10000 : ℝ)) / ((5 * k + 1 : ℕ) : ℝ) + 19 * (75 / 1000000 : ℝ))) := by
    have hterm : ∀ j ∈ Finset.Icc 5 J,
        (∑ p ∈ (Finset.Ioc 0 (Nat.floor (X ^ ((1 : ℝ) / (j : ℕ))))).filter Nat.Prime,
          (p : ℝ) ^ (j * k)) / (j : ℝ) ≤
        B * ((1 / 5 : ℝ) * (Real.exp (-((3 / 10 : ℝ) * r)) / ((5 * k + 1 : ℕ) : ℝ) + Real.exp (-r / 2))) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      refine (hge3_bound j (by lia)).trans (mul_le_mul_of_nonneg_left ?_ hB_pos.le)
      have hj5 : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have h1j : 1 / (j : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hj5
      have hexp : Real.exp (-((1 / 2 - 1 / (j : ℝ)) * r)) ≤ Real.exp (-((3 / 10 : ℝ) * r)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hden : ((5 * k + 1 : ℕ) : ℝ) ≤ ((j * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 5 * k + 1 ≤ j * k + 1 by nlinarith [hj.1])
      exact mul_le_mul h1j (add_le_add (div_le_div₀ (Real.exp_pos _).le hexp (by positivity) hden) le_rfl)
        (by positivity) (by norm_num)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((J + 1 - 5 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * r := by
      have h1 : ((J + 1 - 5 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show J + 1 - 5 ≤ J by lia)
      have h2 : (J : ℝ) ≤ r / Real.log 2 := Nat.floor_le (div_nonneg (by linarith) (Real.log_pos (by norm_num)).le)
      have h3 : r / Real.log 2 ≤ (3 / 2 : ℝ) * r := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith [log_2_bounds.1]
      exact (h1.trans h2).trans h3
    have hdec1 := mul_exp_neg_le_of_ge (r := r) (r0 := 19) (c := 3 / 10) (by norm_num) (by norm_num) hr
    have hdec2 := mul_exp_neg_le_of_ge (r := r) (r0 := 19) (c := 1 / 2) (by norm_num) (by norm_num) hr
    have h1 : r * Real.exp (-((3 / 10 : ℝ) * r)) ≤ 19 * (34 / 10000 : ℝ) := by
      have : -((3 / 10 : ℝ) * 19) = -(57 / 10 : ℝ) := by ring
      rw [this] at hdec1; exact hdec1.trans (mul_le_mul_of_nonneg_left exp_neg_3tenths_19_le (by norm_num))
    have h2 : r * Real.exp (-r / 2) ≤ 19 * (75 / 1000000 : ℝ) := by
      have he1 : -r / 2 = -((1 / 2 : ℝ) * r) := by ring
      have he2 : -((1 / 2 : ℝ) * 19) = -(19 / 2 : ℝ) := by ring
      rw [he1]; rw [he2] at hdec2; exact hdec2.trans (mul_le_mul_of_nonneg_left exp_neg_half_19_le (by norm_num))
    have hnn : 0 ≤ B * ((1 / 5 : ℝ) * (Real.exp (-((3 / 10 : ℝ) * r)) / ((5 * k + 1 : ℕ) : ℝ) + Real.exp (-r / 2))) := by
      positivity
    calc ((J + 1 - 5 : ℕ) : ℝ) * (B * ((1 / 5 : ℝ) * (Real.exp (-((3 / 10 : ℝ) * r)) / ((5 * k + 1 : ℕ) : ℝ) + Real.exp (-r / 2))))
        ≤ ((3 / 2 : ℝ) * r) * (B * ((1 / 5 : ℝ) * (Real.exp (-((3 / 10 : ℝ) * r)) / ((5 * k + 1 : ℕ) : ℝ) + Real.exp (-r / 2)))) :=
          mul_le_mul_of_nonneg_right hcard hnn
      _ = B * ((3 / 10 : ℝ) * ((r * Real.exp (-((3 / 10 : ℝ) * r))) / ((5 * k + 1 : ℕ) : ℝ) + r * Real.exp (-r / 2))) := by ring
      _ ≤ B * ((3 / 10 : ℝ) * ((19 * (34 / 10000 : ℝ)) / ((5 * k + 1 : ℕ) : ℝ) + 19 * (75 / 1000000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_le_add (div_le_div_of_nonneg_right h1 (by positivity)) h2) (by norm_num)) hB_pos.le
  -- Seam term at `10^6`: `≤ B * (1 / 10000)`!
  have hseam : (5 / 2 : ℝ) * 1000 * ((1000000 : ℝ) ^ k / Real.log (1000000 : ℝ)) ≤ B * (1 / 10000 : ℝ) := by
    have hB_eq : B = X ^ k * Real.exp (r / 2) := by
      dsimp [B, X, q]; rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hB_eq]
    have hpow : (1000000 : ℝ) ^ k ≤ (1 / 170 : ℝ) * X ^ k := by
      have h1 : (1000000 : ℝ) / X ≤ 1 / 170 := by
        rw [div_le_iff₀ hX_pos]; linarith only [exp_19_bounds.1, hX_ge19]
      have h2 : ((1000000 : ℝ) / X) ^ k ≤ (1 / 170 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      have h3 : (1 / 170 : ℝ) ^ k ≤ 1 / 170 := by
        calc (1 / 170 : ℝ) ^ k ≤ (1 / 170 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
          _ = 1 / 170 := pow_one _
      rw [div_pow, div_le_iff₀ (pow_pos hX_pos k)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg hX_pos.le k))
    have her2 : (13000 : ℝ) ≤ Real.exp (r / 2) := by
      have h1 : Real.exp (19 / 2 : ℝ) ≤ Real.exp (r / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (13000 : ℝ) ≤ Real.exp (19 / 2 : ℝ) := by
        have hlo := exp_ge_of_lo18 19 2 (by decide) (by decide) 13000 (by
          have hv : 13000 * SW18 ≤ expPosLo18 19 2 := by decide +kernel
          rw [le_div_iff₀ SW18_real_pos]; exact_mod_cast hv)
        simpa using hlo
      exact h2.trans h1
    have hlog_inv : 1 / Real.log (1000000 : ℝ) ≤ 1 / (138 / 10 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) log_1e6_ge
    have h1 : (5 / 2 : ℝ) * 1000 * ((1000000 : ℝ) ^ k / Real.log (1000000 : ℝ)) ≤
        (5 / 2 : ℝ) * 1000 * (((1 / 170 : ℝ) * X ^ k) * (1 / (138 / 10 : ℝ))) := by
      rw [show (1000000 : ℝ) ^ k / Real.log (1000000 : ℝ) = (1000000 : ℝ) ^ k * (1 / Real.log (1000000 : ℝ)) by ring]
      have hl_nn : 0 ≤ 1 / Real.log (1000000 : ℝ) := one_div_nonneg.mpr (Real.log_nonneg (by norm_num))
      exact mul_le_mul_of_nonneg_left (mul_le_mul hpow hlog_inv hl_nn (by positivity)) (by norm_num)
    nlinarith only [h1, her2, pow_nonneg hX_pos.le k]
  -- `fX` term: `exp(-r/2) / r ≤ (75 / 1000000) / 19`
  have hfX_num : Real.exp (-r / 2) / r ≤ (75 / 1000000 : ℝ) / 19 :=
    div_le_div₀ (by norm_num) ((Real.exp_le_exp.mpr (by linarith)).trans exp_neg_half_19_le) (by norm_num) hr
  -- Combine all pieces and discharge `k ∈ {1, 2, 3, 4, 5, 6}` cleanly by `norm_num`!
  refine hstep1.trans ?_
  rw [hpp_eq, hIcc_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hj3' := (hge3_bound 3 (by decide)).trans (mul_le_mul_of_nonneg_left hj3_num hB_pos.le)
  have hj4' := (hge3_bound 4 (by decide)).trans (mul_le_mul_of_nonneg_left hj4_num hB_pos.le)
  have hj2' := hj2_bound.trans (mul_le_mul_of_nonneg_left hj2_num hB_pos.le)
  have hsum_tot :
      (5 / 2 : ℝ) * 1000 * ((1000000 : ℝ) ^ k / Real.log (1000000 : ℝ)) +
      ((∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / (2 : ℕ))⌋₊).filter Nat.Prime, (p : ℝ) ^ (2 * k)) / (2 : ℕ) +
       ((∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / (3 : ℕ))⌋₊).filter Nat.Prime, (p : ℝ) ^ (3 * k)) / (3 : ℕ) +
        ((∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / (4 : ℕ))⌋₊).filter Nat.Prime, (p : ℝ) ^ (4 * k)) / (4 : ℕ) +
         ∑ j ∈ Finset.Icc 5 J,
           (∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / (j : ℕ))⌋₊).filter Nat.Prime, (p : ℝ) ^ (j * k)) / (j : ℝ)))) ≤
      B * ((1 / 10000 : ℝ) +
        (1 / 2 : ℝ) * (nppMainHi (2 * k) (19 / 2) +
          (2 / 25 : ℝ) * (19 / 2 : ℝ) * (87 / 10000 : ℝ) +
          (3 / 5 : ℝ) * (2232 / 10000 : ℝ) ^ (2 * k + 1)) +
        (1 / 3 : ℝ) * ((422 / 10000 : ℝ) / ((3 * k + 1 : ℕ) : ℝ) + (75 / 1000000 : ℝ)) +
        (1 / 4 : ℝ) * ((87 / 10000 : ℝ) / ((4 * k + 1 : ℕ) : ℝ) + (75 / 1000000 : ℝ)) +
        (3 / 10 : ℝ) * ((19 * (34 / 10000 : ℝ)) / ((5 * k + 1 : ℕ) : ℝ) + 19 * (75 / 1000000 : ℝ))) := by
    have h2c : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have h3c : ((3 : ℕ) : ℝ) = 3 := by norm_num
    have h4c : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h2c] at hj2' ⊢; rw [h3c] at hj3' ⊢; rw [h4c] at hj4' ⊢
    linarith only [hseam, hj2', hj3', hj4', hj5_bound]
  refine hsum_tot.trans (mul_le_mul_of_nonneg_left ?_ hB_pos.le)
  have hcheck := prime_power_excess_num_check hk1 hk6
  have hr_mono : (1 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * 19 ≤
      (1 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  linarith only [hcheck, hr_mono, hfX_num]

/-- Tight lower bound for `normPrimePowerReal k r` (`1 ≤ k ≤ 6`, `r ≥ 8`). -/
theorem normPrimePowerReal_lower_tight (hGRH : CitedPremises.UpstreamGRHPremise)
    {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) {r : ℝ} (hr : 8 ≤ r) :
    nppMainLo k r - nppErrTight k r ≤ normPrimePowerReal k r := by
  set A := Nat.floor (Real.exp 8)
  set M := Nat.floor (Real.exp r)
  set X := Real.exp r
  set q : ℝ := ((k + 1 : ℕ) : ℝ)
  have hAM_le : A ≤ M := Nat.floor_mono (Real.exp_le_exp.mpr hr)
  have hsub_ge : (∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) ^ k) ≤
      ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (p : ℝ) ^ k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ) ^ k) ?_ fun p _ _ => pow_nonneg (Nat.cast_nonneg p) k
    intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.2.two_le, hp.1.2⟩, hp.2⟩
  -- `nppMainLo k 8 + 6/1000 ≤ 3/5`
  have he8_lo : Real.exp (q * 8) * nppMainLo k 8 + (6 / 1000 : ℝ) * Real.exp (q * 8) ≤
      Real.exp (q * r) * ((3 / 5 : ℝ) * Real.exp (-(q * (r - 8)))) := by
    have hqr_eq : Real.exp (q * 8) = Real.exp (q * r) * Real.exp (-(q * (r - 8))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmlo8 : nppMainLo k 8 ≤ 1 / 10 := by
      unfold nppMainLo
      have hd16 : (16 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * 8 := by
        have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by lia)
        linarith
      have h1 : 1 / (((k + 1 : ℕ) : ℝ) * 8) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hd16
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 := pow_le_pow_left₀ (by positivity) h1 3
      have h4 := pow_le_pow_left₀ (by positivity) h1 4
      simp only [div_pow, one_pow] at h2 h3 h4
      have h3' : 2 / (((k + 1 : ℕ) : ℝ) * 8) ^ 3 ≤ 2 * (1 / 16) ^ 3 := by rw [div_eq_mul_one_div]; linarith
      have h4' : 6 / (((k + 1 : ℕ) : ℝ) * 8) ^ 4 ≤ 6 * (1 / 16) ^ 4 := by rw [div_eq_mul_one_div]; linarith
      linarith
    rw [hqr_eq]
    have hpe : 0 ≤ Real.exp (q * r) * Real.exp (-(q * (r - 8))) := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    nlinarith
  have hXhalf : X ^ ((k : ℝ) + 1 / 2) = Real.exp (q * r) * Real.exp (-r / 2) := by
    dsimp [X, q]; rw [← Real.exp_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hfX_eq : X ^ k / r = Real.exp (q * r) * Real.exp (-r / 2) * (Real.exp (-r / 2) / r) := by
    dsimp [X, q]; rw [← Real.exp_nat_mul]
    have : Real.exp ((((k + 1 : ℕ) : ℝ)) * r) * Real.exp (-r / 2) * Real.exp (-r / 2) = Real.exp ((k : ℝ) * r) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    rw [mul_div_assoc', this]
  unfold normPrimePowerReal nppErrTight
  rw [le_div_iff₀ (Real.exp_pos _)]
  by_cases hr19 : r ≤ 19
  · -- Case `8 ≤ r ≤ 19`: use `Chebyshev.theta` directly (zero prime-power excess!)
    have htheta_err : ∀ t : ℝ, 2980 ≤ t → t ≤ X →
        |Chebyshev.theta t - t| ≤ (199 / 5000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
      intro t ht1 ht2
      have ht_mid : t ≤ 178683908 := ht2.trans ((Real.exp_le_exp.mpr hr19).trans exp_19_le_mid)
      by_cases h1 : t ≤ 163844
      · exact abs_theta_sub_le_small ht1 h1
      · push Not at h1
        have h2 := abs_theta_sub_le_mid h1.le ht_mid
        have hnn : 0 ≤ Real.sqrt t * (Real.log t) ^ 2 := by positivity
        linarith
    have hsand := (abel_prime_pow_sandwich hk1 (by lia) hr Chebyshev.theta htheta_err).1
    have hT_eq_pr : (∑ m ∈ Finset.Ioc A M, (Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - 1 : ℕ) : ℝ)) *
          ((m : ℝ) ^ k / Real.log (m : ℝ))) =
        ∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) ^ k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_Ioc] at hm
      have hA2 : 2 ≤ A := by
        dsimp [A]; rw [Nat.le_floor_iff (Real.exp_pos 8).le]; push_cast; linarith [exp_8_bounds.1]
      have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by lia))
      rw [theta_step_eq m (by lia)]
      split_ifs with hp
      · rw [mul_div_cancel₀ _ hlog_pos.ne']
      · ring
    have hslack : Real.exp (-r / 2) / r ≤
        (1 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r +
        (199 / 5000 : ℝ) * (((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
      have h1 : Real.exp (-r / 2) / r ≤ (184 / 10000 : ℝ) / 8 :=
        div_le_div₀ (by norm_num) ((Real.exp_le_exp.mpr (by linarith)).trans exp_neg_4_le) (by norm_num) hr
      have h2 : (1 / 5000 : ℝ) * (8 : ℝ) ≤
          (1 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r := by
        have hrat : (1 : ℝ) ≤ ((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
          rw [one_le_div (by positivity)]; push_cast; linarith
        nlinarith
      have h3 : (199 / 5000 : ℝ) * (1 / 4 : ℝ) ≤
          (199 / 5000 : ℝ) * (((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
        have hrat : (1 / 4 : ℝ) ≤ ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have hkR : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
          push_cast; nlinarith
        nlinarith
      linarith
    have hmain_comb :
        X ^ k / r +
        (199 / 5000 : ℝ) * X ^ ((k : ℝ) + 1 / 2) *
          ((((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r -
            ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) ≤
        Real.exp (q * r) * ((((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * r * Real.exp (-r / 2)) := by
      rw [hfX_eq, hXhalf]
      have hfrac : (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) =
          (200 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity]; ring
      rw [hfrac]
      have h1 := mul_le_mul_of_nonneg_left hslack (mul_nonneg (Real.exp_pos (q * r)).le (Real.exp_pos (-r / 2)).le)
      have h2 : Real.exp (q * r) * Real.exp (-r / 2) * (Real.exp (-r / 2) / r) +
          (199 / 5000 : ℝ) * (Real.exp (q * r) * Real.exp (-r / 2)) *
            ((((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r -
              ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) ≤
          Real.exp (q * r) * Real.exp (-r / 2) *
            ((200 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r) := by linarith only [h1]
      exact h2.trans (le_of_eq (by ring))
    rw [hT_eq_pr] at hsand; linarith
  · -- Case `r > 19`: use `swChebS` + `prime_power_excess_le`!
    push Not at hr19
    have hsand := (abel_prime_pow_sandwich hk1 (by lia) hr swChebS (fun t ht _ => abs_swChebS_sub_le hGRH ht)).1
    have hexcess := prime_power_excess_le hGRH hk1 hk6 hr19.le
    have hT_split :
        (∑ m ∈ Finset.Ioc A M, (swChebS (m : ℝ) - swChebS ((m - 1 : ℕ) : ℝ)) * ((m : ℝ) ^ k / Real.log (m : ℝ))) -
        (∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) ^ k) =
        ∑ m ∈ Finset.Ioc A M,
          ((swChebS (m : ℝ) - swChebS ((m - 1 : ℕ) : ℝ)) - (if m.Prime then Real.log (m : ℝ) else 0)) *
            ((m : ℝ) ^ k / Real.log (m : ℝ)) := by
      rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_Ioc] at hm
      have hA2 : 2 ≤ A := by
        dsimp [A]; rw [Nat.le_floor_iff (Real.exp_pos 8).le]; push_cast; linarith [exp_8_bounds.1]
      have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by lia))
      by_cases hp : m.Prime
      · simp only [hp, ↓reduceIte]; field_simp [hlog_pos.ne']
      · simp only [hp, ↓reduceIte, sub_zero]
    have hfrac : (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) =
        (200 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity]; ring
    have hmain_comb :
        X ^ k / r +
        (199 / 5000 : ℝ) * X ^ ((k : ℝ) + 1 / 2) *
          ((((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r -
            ((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) +
        Real.exp (q * r) * Real.exp (-r / 2) *
          ((1 / 5000 : ℝ) * (((4 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * r +
           (199 / 5000 : ℝ) * (((8 * k + 2 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) -
           Real.exp (-r / 2) / r) =
        Real.exp (q * r) * ((((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * r * Real.exp (-r / 2)) := by
      rw [hfX_eq, hXhalf, hfrac]; ring
    linarith

theorem normPrimePowerReal_bounds (hGRH : CitedPremises.UpstreamGRHPremise)
    {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) {r : ℝ} (hr : 8 ≤ r) :
    nppMainLo k r - nppErr k r ≤ normPrimePowerReal k r ∧
      normPrimePowerReal k r ≤ nppMainHi k r + nppErr k r :=
  ⟨by linarith [normPrimePowerReal_lower_tight hGRH hk1 hk6 hr, nppErrTight_le_nppErr k r],
   by linarith [normPrimePowerReal_upper_tight hGRH hk1 (by lia) hr, nppErrTight_le_nppErr k r]⟩

/-- Linear-mode exact envelopes for `k = 1` (`r ≥ 8`). -/
def flExact (r : ℝ) : ℝ :=
  1 / (2 * r) + 1 / (4 * r ^ 2) + 1 / (4 * r ^ 3) -
    (r / 15) * Real.exp (-r / 2) - 8000000 * Real.exp (-(2 * r))

def klExact (r : ℝ) : ℝ :=
  1 / (2 * r) + 1 / (4 * r ^ 2) + 13 / (40 * r ^ 3) +
    (r / 15) * Real.exp (-r / 2) + 8000000 * Real.exp (-(2 * r))

theorem normPrimePowerReal_one_lin_bounds (hGRH : CitedPremises.UpstreamGRHPremise)
    {r : ℝ} (hr : 8 ≤ r) :
    flExact r ≤ normPrimePowerReal 1 r ∧ normPrimePowerReal 1 r ≤ klExact r := by
  have hlo := normPrimePowerReal_lower_tight hGRH (k := 1) (by decide) (by decide) hr
  have hhi := normPrimePowerReal_upper_tight hGRH (k := 1) (by decide) (by decide) hr
  have he16 : (3 / 5 : ℝ) * Real.exp (-(((1 + 1 : ℕ) : ℝ) * (r - 8))) ≤ 8000000 * Real.exp (-(2 * r)) := by
    have hsplit : Real.exp (-(((1 + 1 : ℕ) : ℝ) * (r - 8))) = Real.exp 8 * Real.exp 8 * Real.exp (-(2 * r)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num; ring
    rw [hsplit]
    have he8_le : Real.exp 8 ≤ 2981 := by linarith [exp_8_bounds.2]
    have h8 : Real.exp 8 * Real.exp 8 ≤ 2981 * 2981 :=
      mul_le_mul he8_le he8_le (Real.exp_pos 8).le (by norm_num)
    nlinarith [Real.exp_pos (-(2 * r))]
  have hr0 : (0 : ℝ) < r := by linarith
  have hml : 1 / (2 * r) + 1 / (4 * r ^ 2) + 1 / (4 * r ^ 3) ≤ nppMainLo 1 r := by
    unfold nppMainLo
    have h1 : 1 / (((1 + 1 : ℕ) : ℝ) * r) + 1 / (((1 + 1 : ℕ) : ℝ) * r) ^ 2 +
        2 / (((1 + 1 : ℕ) : ℝ) * r) ^ 3 + 6 / (((1 + 1 : ℕ) : ℝ) * r) ^ 4 -
        (1 / (2 * r) + 1 / (4 * r ^ 2) + 1 / (4 * r ^ 3)) = 3 / (8 * r ^ 4) := by
      push_cast; field_simp [hr0.ne']; ring
    have hnn : 0 ≤ 3 / (8 * r ^ 4) := by positivity
    linarith
  have hmh : nppMainHi 1 r ≤ 1 / (2 * r) + 1 / (4 * r ^ 2) + 13 / (40 * r ^ 3) := by
    unfold nppMainHi
    have h1 : (1 / (2 * r) + 1 / (4 * r ^ 2) + 13 / (40 * r ^ 3)) -
        (1 / (((1 + 1 : ℕ) : ℝ) * r) + 1 / (((1 + 1 : ℕ) : ℝ) * r) ^ 2 +
         2 / (((1 + 1 : ℕ) : ℝ) * r) ^ 3 + 8 / (((1 + 1 : ℕ) : ℝ) * r) ^ 4) =
        (3 * r - 20) / (40 * r ^ 4) := by
      push_cast; field_simp [hr0.ne']; ring
    have hnn : 0 ≤ (3 * r - 20) / (40 * r ^ 4) := div_nonneg (by linarith) (by positivity)
    linarith
  have herr_eq : (((4 * 1 + 1 : ℕ) : ℝ) / ((25 * (2 * 1 + 1) : ℕ) : ℝ)) * r * Real.exp (-r / 2) =
      (r / 15) * Real.exp (-r / 2) := by norm_num; ring
  unfold flExact klExact; unfold nppErrTight at hlo hhi; rw [herr_eq] at hlo hhi
  constructor <;> linarith

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
