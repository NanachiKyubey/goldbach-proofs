import MellinGridGram
import MellinZeroBins
import MellinZeroWindow

namespace GoldbachBridge.GRHTransfer

open Finset MellinGrid
open Formalism.MainNotions
open scoped Classical

/-- A coefficient per zero, with its order kept as a separate counting weight. -/
noncomputable def mellinBareCoeff (X δ : ℝ) (ρ : ℂ) : ℂ :=
  ((((1+δ:ℝ):ℂ)^ρ-1)/ρ) * Complex.exp (((Real.log (X/2)*ρ.im:ℝ):ℂ)*Complex.I)

theorem mellin_window_coeff_factor (X δ : ℝ) (ρ : ℂ) :
    (mellinMultiplicity ρ:ℂ)*mellinBareCoeff X δ ρ = mellinWindowCoeff X δ ρ := by
  simp only [mellinBareCoeff,mellinWindowCoeff,mul_assoc]

theorem mellin_bare_coeff_le (hζ : MellinZetaStrip) {X δ T : ℝ}
    (hδ : 0 ≤ δ) {ρ : ℂ} (hρ : ρ ∈ mellinZeros T) : ‖mellinBareCoeff X δ ρ‖ ≤ δ := by
  rw [mellinBareCoeff,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact mellin_window_quotient_norm_le hδ (mellin_zero_re hζ hρ)

theorem mellin_bare_coeff_ordinate (hζ : MellinZetaStrip) {X δ T : ℝ}
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) {ρ : ℂ} (hρ : ρ ∈ mellinZeros T) (hz : 0 < |ρ.im|) :
    ‖mellinBareCoeff X δ ρ‖ ≤ 3/|ρ.im| := by
  rw [mellinBareCoeff,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_div]
  have hs := Complex.abs_im_le_norm ρ
  refine (div_le_div_of_nonneg_right ?_ (norm_nonneg ρ)).trans
    (div_le_div_of_nonneg_left (by norm_num) hz hs)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1+δ),
    mellin_zero_re hζ hρ, ← Real.sqrt_eq_rpow]
  linarith [(Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).mpr (show 1+δ ≤ 2^2 by linarith)]

theorem mellin_window_polynomial_on_grid (X δ T : ℝ) (N j : ℕ) :
    mellinWindowPolynomial X δ T ((j:ℝ)/N) = gridValue (mellinZeros T) Complex.im
      (fun ρ => (mellinMultiplicity ρ:ℂ)*mellinBareCoeff X δ ρ) N j := by
  apply sum_congr rfl
  intro ρ _
  simp only [mellin_window_coeff_factor,gridPhase]
  congr 2
  push_cast
  ring

/-- Finite spectral mean square on the actual zeta zeros. This version keeps the
truncation height visible and uses the uniform interval-length coefficient bound. -/
theorem mellin_zero_grid_finite (hζ : MellinZetaStrip) (X δ T : ℝ) (N B : ℕ)
    (hN : 0 < N) (hδ : 0 ≤ δ) (hT : 2 ≤ T) (hband : 2*T ≤ N)
    (hbin : ∀ k : ℤ, ∑ ρ ∈ (mellinZeros T).filter (fun ρ => ⌊ρ.im⌋=k), mellinMultiplicity ρ ≤ B) :
    ∑ j ∈ range N, ‖mellinWindowPolynomial X δ T ((j:ℝ)/N)‖^2 ≤
      32*N*(1+Real.log (2*T+2))*B*((2*T+5)*B*δ^2) := by
  simp_rw [mellin_window_polynomial_on_grid]
  have h := mellin_grid_weighted_mean_square (mellinZeros T) Complex.im (mellinBareCoeff X δ)
    mellinMultiplicity N B T hN (by linarith) hband (fun _ hρ => mellin_ordinate_abs_le hρ) hbin
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by
    have : 0 ≤ Real.log (2*T+2) := Real.log_nonneg (by linarith)
    positivity)
  calc
    _ ≤ ∑ ρ ∈ mellinZeros T, (mellinMultiplicity ρ:ℝ)*δ^2 :=
      sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mellin_bare_coeff_le hζ hδ hρ) 2) (Nat.cast_nonneg _)
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (mellin_total_multiplicity hT hbin) (sq_nonneg _)

end GoldbachBridge.GRHTransfer
