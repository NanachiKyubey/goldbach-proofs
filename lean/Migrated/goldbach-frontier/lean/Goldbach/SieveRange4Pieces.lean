import Goldbach.SieveRange4PiecesAuxDecomp
import Goldbach.SieveRange4PiecesAuxModes
import Goldbach.SieveRange4PiecesAuxLevel
import Batteries.Tactic.OpenPrivate

/-! The physical sieve pieces and the Type I square mass on the upper spectrum. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (eps_pos one_lt_x one_le_L bmin_ge_one)
open private upper_subset_grid average_squared from Goldbach.SieveRangePieces

theorem sr4_typeI_mass_of : sr4_typeI_mass := by
  intro p₃
  let p := p₃.primeSide
  have heps := eps_pos p
  obtain ⟨Xt, _, ht⟩ := sr4_typeI_level_of p₃
  obtain ⟨Xe, _, he⟩ := sr_level_energy_of (srEps p) heps
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of 2 (srEps p) 10 heps
  refine ⟨max Xt (max Xe Xl), by omega, ?_⟩
  intro X hX A hA hAY
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  let U := srUpper X A (srBmin X p)
  let S := x X ^ (sr4Level + srR p)
  let E := x X ^ srEps p
  let R := x X ^ (sr4Theta + 2 * srR p) / m A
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
    apply le_trans _ (sr_spectrum_size_of X A hX3 hA hAY)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have hsquare : S ^ 2 = x X ^ (1 + (sr4Theta + 2 * srR p)) := by
    dsimp only [S]
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    norm_num [sr4Level, sr4Theta]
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
      apply average_squared U (sr4TypeI X p₃) E S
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
