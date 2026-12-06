import GRHCharacterSum
import MellinZetaStrip

namespace GoldbachBridge.GRHTransfer

open Finset GlobalTheory.Mem.An GlobalTheory.ExplicitFormulaRight Formalism.MainNotions

noncomputable section

/-- Distinct nontrivial zeros of the principal character of conductor one, at both signs
of the ordinate, including the two height boundaries. -/
def mellinZeros (T : ℝ) : Finset ℂ := (zfin (1 : DirichletCharacter ℂ 1) 0 T).toFinset

def mellinMultiplicity (ρ : ℂ) : ℕ := zmult (1 : DirichletCharacter ℂ 1) ρ

/-- Frequency coefficient for the start point `(X/2)*exp t`. It is independent of `t`. -/
def mellinWindowCoeff (X δ : ℝ) (ρ : ℂ) : ℂ :=
  (mellinMultiplicity ρ : ℂ) * ((((1 + δ : ℝ) : ℂ) ^ ρ - 1) / ρ) *
    Complex.exp (((Real.log (X / 2) * ρ.im : ℝ) : ℂ) * Complex.I)

theorem mellin_zero_re (hζ : MellinZetaStrip) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ mellinZeros T) : ρ.re = 1 / 2 := by
  obtain ⟨h0, h1, _, hz⟩ := (zfin (1 : DirichletCharacter ℂ 1) 0 T).mem_toFinset.mp hρ
  exact hζ ρ h0 h1 (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz)

/-- The real derivative of `u^ρ/ρ` has norm at most one on `u≥1`
when the real part of `ρ` is one half. -/
theorem mellin_window_quotient_norm_le {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℂ}
    (hr : ρ.re = 1 / 2) : ‖((((1 + δ : ℝ) : ℂ) ^ ρ - 1) / ρ)‖ ≤ δ := by
  have hρ : ρ ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  have hb : (1 : ℝ) ≤ 1 + δ := by linarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => (u : ℂ) ^ ρ / ρ)
    (f' := fun u : ℝ => (u : ℂ) ^ (ρ - 1)) (C := 1)
    (a := 1) (b := 1 + δ) (fun u hu => by
      have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)
      simpa only [sub_add_cancel] using
        (hasDerivAt_ofReal_cpow_const' (r := ρ - 1) hu0 (by
          intro e
          apply hρ
          linear_combination e)).hasDerivWithinAt) (fun u hu => by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one hu.1)]
      apply Real.rpow_le_one_of_one_le_of_nonpos hu.1
      simp only [Complex.sub_re, Complex.one_re, hr]
      norm_num) (1 + δ) ⟨hb, le_rfl⟩
  simpa [sub_div] using h

theorem mellin_window_coeff_norm_le (hζ : MellinZetaStrip) {X δ T : ℝ}
    (hδ : 0 ≤ δ) {ρ : ℂ} (hρ : ρ ∈ mellinZeros T) :
    ‖mellinWindowCoeff X δ ρ‖ ≤ (mellinMultiplicity ρ : ℝ) * δ := by
  rw [mellinWindowCoeff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (mellin_window_quotient_norm_le hδ
    (mellin_zero_re hζ hρ)) (Nat.cast_nonneg _)

/-- A separate ordinate-decay bound for heights much larger than the inverse width. -/
theorem mellin_window_coeff_norm_le_reciprocal (hζ : MellinZetaStrip)
    {X δ T : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) {ρ : ℂ} (hρ : ρ ∈ mellinZeros T) :
    ‖mellinWindowCoeff X δ ρ‖ ≤ (mellinMultiplicity ρ : ℝ) * (3 / ‖ρ‖) := by
  rw [mellinWindowCoeff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_mul, Complex.norm_natCast, norm_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 1 + δ by linarith),
    mellin_zero_re hζ hρ, ← Real.sqrt_eq_rpow, norm_one]
  have hs : Real.sqrt (1 + δ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  linarith

private theorem cpow_critical_start {u : ℝ} (hu : 0 < u) {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    (u : ℂ) ^ ρ = (Real.sqrt u : ℂ) *
      Complex.exp (((Real.log u * ρ.im : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu, Complex.ofReal_exp,
    ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_mul]
  congr 1
  nth_rw 1 [← Complex.re_add_im ρ]
  rw [hr]
  push_cast
  ring

/-- The two endpoint contributions of one zero have the same phase
origin, so the only sample-dependent exponential has frequency `ρ.im`. -/
theorem mellin_window_zero_difference (hζ : MellinZetaStrip)
    {X δ t T : ℝ} (hX : 0 < X) (hδ : 0 ≤ δ) {ρ : ℂ} (hρ : ρ ∈ mellinZeros T) :
    let x := (X / 2) * Real.exp t
    (mellinMultiplicity ρ : ℂ) * (((((1 + δ) * x : ℝ) : ℂ) ^ ρ) / ρ) -
      (mellinMultiplicity ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) =
        (Real.sqrt x : ℂ) * (mellinWindowCoeff X δ ρ *
          Complex.exp (((t * ρ.im : ℝ) : ℂ) * Complex.I)) := by
  let x := (X / 2) * Real.exp t
  have hx : 0 < x := by dsimp [x]; positivity
  have hxlog : Real.log x = Real.log (X / 2) + t := by
    dsimp only [x]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hphase : Complex.exp (((Real.log x * ρ.im : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.log (X / 2) * ρ.im : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t * ρ.im : ℝ) : ℂ) * Complex.I) := by
    rw [hxlog, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  change (mellinMultiplicity ρ : ℂ) * (((((1 + δ) * x : ℝ) : ℂ) ^ ρ) / ρ) -
    (mellinMultiplicity ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) = _
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by linarith : 0 ≤ 1 + δ) hx.le,
    cpow_critical_start hx (mellin_zero_re hζ hρ), hphase]
  unfold mellinWindowCoeff
  ring

end
end GoldbachBridge.GRHTransfer
