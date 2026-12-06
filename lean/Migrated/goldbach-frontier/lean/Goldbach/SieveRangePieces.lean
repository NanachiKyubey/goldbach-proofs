import Goldbach.SieveRangePiecesAuxDecomp
import Goldbach.SieveRangePiecesAuxModes
import Goldbach.SieveRangePiecesAuxLevel

/-! Exact sieve pieces and the Type I square mass on the upper spectrum. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace SieveRangePieces

private theorem upper_subset_grid (X : ℕ) (A : Finset ℕ) (b : ℝ) :
    srUpper X A b ⊆ grid (P X) := (filter_subset _ _).trans (filter_subset _ _)

private theorem squared_pointwise {f E U V : ℝ} (hf : 0 ≤ f) (hle : f ≤ E * (U + V)) :
    f ^ 2 ≤ 2 * E ^ 2 * (U ^ 2 + V ^ 2) := by
  calc
    _ ≤ (E * (U + V)) ^ 2 := pow_le_pow_left₀ hf hle 2
    _ = E ^ 2 * (U + V) ^ 2 := mul_pow _ _ _
    _ ≤ E ^ 2 * (2 * (U ^ 2 + V ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (U - V)]) (sq_nonneg _)
    _ = _ := by ring

private theorem average_squared {X : ℕ} (U : Finset ℕ) (f : ℝ → ℂ) (E S : ℝ)
    (h : ∀ k ∈ U, ‖f (α_k X k)‖ ≤ E * (S + x X / B_k X k)) :
    gridMean (P X) U f ≤ 2 * E ^ 2 *
      (S ^ 2 * ((U.card : ℝ) / P X) + srAvg X U (fun k => (x X / B_k X k) ^ 2)) := by
  have hs : (∑ k ∈ U, ‖f (α_k X k)‖ ^ 2) ≤
      ∑ k ∈ U, 2 * E ^ 2 * (S ^ 2 + (x X / B_k X k) ^ 2) :=
    sum_le_sum fun k hk => squared_pointwise (norm_nonneg _) (h k hk)
  unfold gridMean srAvg
  calc
    _ ≤ (∑ k ∈ U, 2 * E ^ 2 * (S ^ 2 + (x X / B_k X k) ^ 2)) / (P X : ℝ) :=
      div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]; ring

end SieveRangePieces

open SieveRangePieces

theorem sr_typeI_mass_of (divs : sr_divisor_budget) (secondArc : sr_second_arc)
    (spectrumSize : sr_spectrum_size) (levelEnergy : sr_level_energy) : sr_typeI_mass := by
  intro p
  have heps := eps_pos p
  obtain ⟨Xt, _, ht⟩ := sr_typeI_level_of divs secondArc p
  obtain ⟨Xe, _, he⟩ := levelEnergy (srEps p) heps
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of 2 (srEps p) 10 heps
  refine ⟨max Xt (max Xe Xl), by omega, ?_⟩
  intro X hX A hA hAY
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  let U := srUpper X A (srBmin X p)
  let S := x X ^ (1 / 2 + srR p)
  let E := x X ^ srEps p
  let R := x X ^ (2 * srR p) / m A
  let T := 1 / srBmin X p + 1 / m A
  have hm : 0 < m A := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hB1 := bmin_ge_one hX3 p
  have hB0 := zero_lt_one.trans_le hB1
  have hL0 := zero_lt_one.trans_le (one_le_L hX3)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hRT : 0 ≤ R + T := by
    dsimp only [R, T]
    positivity
  have hcard : (U.card : ℝ) / P X ≤ 1 / (srEta X ^ 2 * m A) := by
    apply le_trans _ (spectrumSize X A hX3 hA hAY)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have hsquare : S ^ 2 = x X ^ (1 + 2 * srR p) := by
    dsimp only [S]
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    norm_num
    ring
  have hconstant : S ^ 2 * ((U.card : ℝ) / P X) ≤ (x X ^ (1 + srEps p) / srEta X ^ 2) * R := by
    calc
      _ ≤ S ^ 2 * (1 / (srEta X ^ 2 * m A)) := mul_le_mul_of_nonneg_left hcard (sq_nonneg _)
      _ = (x X / srEta X ^ 2) * R := by
        rw [hsquare, Real.rpow_add hx0, Real.rpow_one]
        dsimp only [R]
        field_simp
      _ ≤ _ := by
        have hp : x X ≤ x X ^ (1 + srEps p) := by
          calc
            _ = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [heps])
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (sq_nonneg _))
          (by dsimp only [R]; positivity)
  have hsmall : 2 / srEta X ^ 2 ≤ E := by
    calc
      _ = 2 * L X ^ 10 := by rw [srEta, div_pow, one_pow, ← pow_mul]; field_simp
      _ ≤ _ := by simpa using hl X (by omega)
  have hpow : E ^ 2 * x X ^ (1 + srEps p) = x X ^ (1 + 3 * srEps p) := by
    dsimp only [E]
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    congr 1
    norm_num
    ring
  have hfinal : (2 / srEta X ^ 2) * x X ^ (1 + 3 * srEps p) ≤ x X ^ (1 + 4 * srEps p) := by
    calc
      _ ≤ E * x X ^ (1 + 3 * srEps p) :=
        mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hx0.le _)
      _ = _ := by
        dsimp only [E]
        rw [← Real.rpow_add hx0]
        congr 1
        ring
  calc
    _ ≤ 2 * E ^ 2 * (S ^ 2 * ((U.card : ℝ) / P X) +
        srAvg X U (fun k => (x X / B_k X k) ^ 2)) := by
      apply average_squared U (srTypeI X p) E S
      intro k hk
      exact ht X (by omega) k (upper_subset_grid X A _ hk) (mem_filter.mp hk).2
    _ ≤ 2 * E ^ 2 * ((x X ^ (1 + srEps p) / srEta X ^ 2) * R +
        (x X ^ (1 + srEps p) / srEta X ^ 2) * T) :=
      mul_le_mul_of_nonneg_left (add_le_add hconstant (he X (by omega) A hA hAY _ hB1)) (by positivity)
    _ = ((2 / srEta X ^ 2) * x X ^ (1 + 3 * srEps p)) * (R + T) := by
      rw [← hpow]
      ring
    _ ≤ x X ^ (1 + 4 * srEps p) * (R + T) := mul_le_mul_of_nonneg_right hfinal hRT
    _ = _ := by dsimp only [R, T]; ring

end
end Goldbach
