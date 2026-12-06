import MellinGridEnergy
import MellinFejer
import MellinGoodPrimeRows
import MellinMeanPrimePairs

namespace GoldbachBridge.GRHTransfer

open Finset Filter MellinGrid Formalism.MainNotions
open scoped Classical

/-- The triangular majorant in time and the two coefficient bounds give a
quadratic logarithmic energy bound at every admissible height, including X/2. -/
theorem mellin_quadratic_grid_energy (hζ : MellinZetaStrip) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X H : ℕ) (T : ℝ), 8 ≤ X → 4 ≤ H → H ≤ X → 2 ≤ T → T ≤ (X:ℝ)/2 →
      ∑ j ∈ range (4*X), ‖mellinWindowPolynomial X ((H:ℝ)/(4*(X:ℝ))) T ((j:ℝ)/(4*(X:ℝ)))‖^2 ≤
        K*(H:ℝ)*(1+Real.log (4*(X:ℝ)))^2 := by
  obtain ⟨C,hC,hBins⟩ := mellin_bins_at_integer_scale
  refine ⟨(32768*64)*C^2,by positivity,?_⟩
  intro X H T hX hH hHX hT hTX
  have hx : (8:ℝ) ≤ X := by exact_mod_cast hX
  have hh : (4:ℝ) ≤ H := by exact_mod_cast hH
  have hhx : (H:ℝ) ≤ X := by exact_mod_cast hHX
  let δ := (H:ℝ)/(4*(X:ℝ))
  let L := 1+Real.log (4*(X:ℝ))
  have hN : 0 < 4*(X:ℝ) := by linarith
  have hd : 0 < δ := div_pos (by linarith) hN
  have hd₁ : δ ≤ 1 := (div_le_one hN).mpr (by linarith)
  obtain ⟨B,hB,hbin⟩ := hBins X T hX hT hTX
  have hband (z : ℂ) (hz : z∈mellinZeros T) (w : ℂ) (hw : w∈mellinZeros T) :
      |z.im-w.im| ≤ ((4*X:ℕ):ℝ) := by
    push_cast
    exact (abs_sub ..).trans (by linarith [mellin_ordinate_abs_le hz,mellin_ordinate_abs_le hw])
  have hG := mellin_grid_fejer_mean_square (mellinZeros T) Complex.im mellinMultiplicity
    (mellinBareCoeff X δ) (4*X) B (by omega) hband hbin
  simp_rw [← mellin_window_polynomial_on_grid] at hG
  push_cast at hG
  have hE := mellin_actual_coefficient_energy hζ X δ T B hd hd₁ hbin
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ 4*(X:ℝ) by linarith)]
  have hb : (B:ℝ) ≤ C*L := hB
  have hEc := hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 64)) hd.le)
  calc
    _ ≤ _ := hG
    _ ≤ 32768*(4*(X:ℝ))*(C*L)*(64*(C*L)*δ) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hEc
        (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by dsimp [δ,L]; field_simp

/-- At the sparse first summands which are themselves prime, the one-sided
argument supplies a prime-pair mean at width A log³. -/
theorem mellin_prime_rows_cubic_window (hζ : MellinZetaStrip) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      A*(1+Real.log (4*(X:ℝ)))^3 ≤ (H:ℝ) → H ≤ X →
      (1/4096:ℝ)*(X:ℝ)*H/(Real.log X)^2 ≤
        ∑ Y ∈ Ioc X (X+H), (((mellinCentralPrimes X).filter fun p => (Y-p).Prime).card:ℝ) := by
  obtain ⟨K,hK,he⟩ := mellin_quadratic_grid_energy hζ
  have hop : MellinPolynomialEnergy 2 K := by
    dsimp only [MellinPolynomialEnergy]
    intro X H hx hh hHX T₀ hT
    exact he X H _ hx hh hHX T₀ hT
  obtain ⟨A,hA,hr⟩ := mellin_good_prime_rows_of_grid_energy hζ (s := 2) le_rfl ⟨K,hK,hop⟩
  refine ⟨A,hA,?_⟩
  filter_upwards [hr,mellin_prime_pair_mean_of_mangoldt (c := (1/1024:ℝ)) (by norm_num)]
    with X hrow hpair
  intro H hl hH
  simpa only [show (1/1024:ℝ)/4=1/4096 by norm_num] using hpair H hH (hrow H hl hH)

end GoldbachBridge.GRHTransfer
