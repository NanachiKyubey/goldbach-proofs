import Goldbach.DoubleSieve2Defs
import Goldbach.SieveRangeShell

/-! # Double sieve 2 · A2w: `ds2_R_norm` (Lemma W1)

Parseval on the full grid, `|f_R|² ≤ 2 R² + 2 ρ² g²`, `R ≤ 2000 log x` (`ds2_R_basic`), `ρ ≤ C₁`
(`ds2_rho_regular`) and the mean square of the model (`modelL2Bound`, `selbergGLog`), as in the stage-1 proof
`SieveRangeShell.centered_norms`. This is `DoubleSieveProfileNorm` with the constant `1000 → 2000`; the
bound `ρ ≤ C₁` is the first conclusion of the regularity of the profile of `R = R₂ + R₅`. -/

namespace Goldbach

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

/-- Lemma W1: the global square norm of the centred overshoot weight. -/
theorem ds2_R_norm_of (hBasic : ds2_R_basic) (hReg : ds2_rho_regular) : ds2_R_norm := by
  intro τ hτ
  obtain ⟨Cρ, hCρ, hρ⟩ := hReg
  obtain ⟨Xρ, hXρ, hρX⟩ := hρ τ hτ
  obtain ⟨Xr, hXr, hR⟩ := hBasic τ hτ
  obtain ⟨C, hC, hSelberg⟩ := selbergGLog
  let K := 16 * 10 ^ 6 + 2 * Cρ ^ 2 * (2 * C + 1)
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun p => ?_⟩
  obtain ⟨Xe, hXe, hBudget⟩ := ps_log_budget_of 36 (1 / 2) 4 (by norm_num)
  refine ⟨max Xe (max Xρ Xr), hXe.trans (le_max_left _ _), fun X hX => ?_⟩
  have hXρ' : Xρ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXr' : Xr ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL := one_le_L hX1
  have hL0 : 0 ≤ L X := zero_le_one.trans hL
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  let R := srR₀ X p.primeSide
  have hRpos : 1 ≤ R := SieveRangeShell.cutoff_pos hX1 p.primeSide
  have hR2 : (R : ℝ) ^ 2 ≤ Real.sqrt (x X) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg R) (cutoff_le_quarter hX1 p.primeSide) 2).trans_eq (by
      rw [← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow]
      norm_num)
  have hW2 : weightBound R ^ 2 ≤ 9 * L X ^ 4 :=
    (pow_le_pow_left₀ (by unfold weightBound; positivity) (cutoff_weight_le hX1 p.primeSide) 2).trans_eq
      (by ring)
  have hbudget : 36 * L X ^ 4 ≤ Real.sqrt (x X) := by
    rw [Real.sqrt_eq_rpow]
    simpa using hBudget X (by omega)
  have hError : 4 * ((R : ℝ) * weightBound R) ^ 2 ≤ x X := calc
    _ = 4 * ((R : ℝ) ^ 2 * weightBound R ^ 2) := by rw [mul_pow]
    _ ≤ 4 * (Real.sqrt (x X) * (9 * L X ^ 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hR2 hW2 (sq_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    _ = (36 * L X ^ 4) * Real.sqrt (x X) := by ring
    _ ≤ Real.sqrt (x X) * Real.sqrt (x X) := mul_le_mul_of_nonneg_right hbudget (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hx.le
  have hModel : ∑ n ∈ Icc 1 (Y X), ‖model R n‖ ^ 2 ≤
      (Y X : ℝ) * (C * L X) + 2 * ((R : ℝ) * weightBound R) ^ 2 := by
    have hG := (hSelberg R hRpos).trans
      (mul_le_mul_of_nonneg_left (cutoff_log_le hX1 p.primeSide) hC.le)
    exact (modelL2Bound R (Y X) (weightBound R) hRpos (ps_model_weights_of R hRpos).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) le_rfl)
  have hRsq : ∀ n : ℕ, ds2R τ X n ^ 2 ≤ (2000 * L X) ^ 2 := fun n => by
    obtain ⟨h0a, h0b, h1, -⟩ := hR X hXr' n
    have h0 : 0 ≤ ds2R τ X n := add_nonneg h0a h0b
    exact pow_le_pow_left₀ h0 (h1.trans (mul_le_mul_of_nonneg_left
      (SieveRangeGap.log_X_le_L hX1) (by norm_num))) 2
  have hρsq : ∀ n : ℕ, ds2Rho τ X n ^ 2 ≤ Cρ ^ 2 := fun n => by
    obtain ⟨h0, h1, -⟩ := (hρX X hXρ').1 n
    exact pow_le_pow_left₀ h0 h1 2
  have hpt : ∀ n ∈ Icc 1 (Y X), ‖ds2fR τ X p.primeSide n‖ ^ 2 ≤
      2 * ((2000 * L X) ^ 2 + Cρ ^ 2 * ‖model R n‖ ^ 2) := fun n hn => by
    have e : ds2fR τ X p.primeSide n = ((ds2R τ X n : ℝ) : ℂ) +
        (-(((ds2Rho τ X n : ℝ) : ℂ) * model R n)) := by
      simp only [ds2fR, hn, if_true, model]
      push_cast
      ring
    rw [e]
    refine (Fourier.norm_add_sq_le_two _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (add_le_add (hRsq n)
      (mul_le_mul_of_nonneg_right (hρsq n) (sq_nonneg _))) (by norm_num)
  have hsum : ∑ n ∈ Icc 1 (Y X), ‖ds2fR τ X p.primeSide n‖ ^ 2 ≤
      2 * ((Y X : ℝ) * (2000 * L X) ^ 2 + Cρ ^ 2 * ∑ n ∈ Icc 1 (Y X), ‖model R n‖ ^ 2) := by
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum]
    simp
  have hErr' : x X ≤ x X * L X ^ 2 := le_mul_of_one_le_right hx.le (one_le_pow₀ hL)
  have hxL : x X * L X ≤ x X * L X ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hx.le
  calc gridMean (P X) (grid (P X)) (ds2RWhole τ X p)
      = ∑ n ∈ Icc 1 (Y X), ‖ds2fR τ X p.primeSide n‖ ^ 2 := full_grid_parseval X _
    _ ≤ 2 * ((Y X : ℝ) * (2000 * L X) ^ 2 + Cρ ^ 2 * ∑ n ∈ Icc 1 (Y X), ‖model R n‖ ^ 2) := hsum
    _ ≤ 2 * ((2 * x X) * (2000 * L X) ^ 2 + Cρ ^ 2 * ((2 * x X) * (C * L X) + x X / 2)) := by
        rw [hY] at hModel ⊢
        gcongr
        linarith
    _ = 16 * 10 ^ 6 * (x X * L X ^ 2) + 2 * Cρ ^ 2 * (2 * C * (x X * L X) + x X / 2) := by ring
    _ ≤ 16 * 10 ^ 6 * (x X * L X ^ 2) + 2 * Cρ ^ 2 * (2 * C * (x X * L X ^ 2) + x X * L X ^ 2) := by
        gcongr
        linarith
    _ = K * x X * L X ^ 2 := by dsimp only [K]; ring

end

end Goldbach
