import MellinSpectralGrid
import MellinTailEnergy

namespace GoldbachBridge.GRHTransfer

open Finset MellinGrid Formalism.MainNotions
open scoped Classical

/-- The multiplicity-weighted coefficient energy after summing the decaying tail. -/
theorem mellin_actual_coefficient_energy (hζ : MellinZetaStrip) (X δ T : ℝ) (B : ℕ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hbin : ∀ k : ℤ, ∑ ρ ∈ (mellinZeros T).filter (fun ρ => ⌊ρ.im⌋=k), mellinMultiplicity ρ ≤ B) :
    ∑ ρ ∈ mellinZeros T, (mellinMultiplicity ρ:ℝ)*‖mellinBareCoeff X δ ρ‖^2 ≤ 64*(B:ℝ)*δ :=
  mellin_tail_energy (mellinZeros T) Complex.im mellinMultiplicity (mellinBareCoeff X δ)
    B δ hδ hδ₁ hbin (fun _ hρ => mellin_bare_coeff_le hζ hδ.le hρ)
      (fun _ hρ => mellin_bare_coeff_ordinate hζ hδ.le hδ₁ hρ)

/-- The unit-bin cap in terms of the outer integer scale, uniformly in every
truncation height covered by the explicit formula. -/
theorem mellin_bins_at_integer_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (T : ℝ), 8 ≤ X → 2 ≤ T → T ≤ (X:ℝ)/2 →
      ∃ B : ℕ, (B:ℝ) ≤ C*(1+Real.log (4*(X:ℝ))) ∧
      ∀ k : ℤ, ∑ ρ ∈ (mellinZeros T).filter (fun ρ => ⌊ρ.im⌋=k), mellinMultiplicity ρ ≤ B := by
  obtain ⟨C,hC,h⟩ := mellin_zero_floor_bins
  refine ⟨C,hC,?_⟩
  intro X T hX hT hTX
  obtain ⟨B,hB,hbins⟩ := h T hT
  have hx : (8:ℝ) ≤ X := by exact_mod_cast hX
  refine ⟨B,hB.trans (mul_le_mul_of_nonneg_left ?_ hC.le),hbins⟩
  exact add_le_add_right (Real.log_le_log (by linarith) (by linarith)) 1

/-- The directly sampled rectangular grid already yields a cubic logarithmic
bound for the full spectral energy, independently of the common height. -/
theorem mellin_cubic_grid_energy (hζ : MellinZetaStrip) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X H : ℕ) (T : ℝ), 8 ≤ X → 4 ≤ H → H ≤ X → 2 ≤ T → T ≤ (X:ℝ)/2 →
      ∑ j ∈ range (4*X), ‖mellinWindowPolynomial X ((H:ℝ)/(4*(X:ℝ))) T ((j:ℝ)/(4*(X:ℝ)))‖^2 ≤
        K*(H:ℝ)*(1+Real.log (4*(X:ℝ)))^3 := by
  obtain ⟨C,hC,hBins⟩ := mellin_bins_at_integer_scale
  refine ⟨2048*C^2,by positivity,?_⟩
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
  have band : 2*T ≤ ((4*X:ℕ):ℝ) := by push_cast; linarith
  have hG := mellin_grid_weighted_mean_square (mellinZeros T) Complex.im (mellinBareCoeff X δ)
    mellinMultiplicity (4*X) B T (by omega) (by linarith) band
    (fun _ hρ => mellin_ordinate_abs_le hρ) hbin
  simp_rw [← mellin_window_polynomial_on_grid] at hG
  push_cast at hG
  have hE := mellin_actual_coefficient_energy hζ X δ T B hd hd₁ hbin
  have hl : 0 ≤ 1+Real.log (2*T+2) := by linarith [Real.log_nonneg (show 1 ≤ 2*T+2 by linarith)]
  have hLL : 1+Real.log (2*T+2) ≤ L := add_le_add_right
    (Real.log_le_log (by linarith) (by linarith)) 1
  have hL : 0 ≤ L := hl.trans hLL
  calc
    _ ≤ _ := hG
    _ ≤ 32*(4*(X:ℝ))*L*(C*L)*(64*(C*L)*δ) := by
      gcongr
      exact hE.trans (by gcongr)
    _ = _ := by dsimp [δ,L]; field_simp; ring

end GoldbachBridge.GRHTransfer
