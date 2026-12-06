import Goldbach.DoubleSieve4PiecesAuxDecomp
import Goldbach.DoubleSieve4PiecesAuxModes
import Goldbach.DoubleSieve4PiecesAuxLevel
import Batteries.Tactic.OpenPrivate

/-! The pieces of the double sieve at `83/641` (prefix identity, Type I multipliers, rectangles)
for both weights `W⁻` on `(X/4, X/2]` and `W⁺` on `(X/2, X]`, and the Type I square mass on the
upper spectrum. Parametrized copy of `DoubleSievePieces*`: marks of at most four primes, score
`< 5·641 + 2 = 1682`, eligibility `d^641 ≤ n^362`, level `362/641`, `insertionSort` for the cell
lists.

Interfaces proved here and in the `DoubleSieve4PiecesAux*` files, as frozen in
`Goldbach/DoubleSieve4Defs.lean`:

* `ds4_prefix_identity_of`, `ds4_rect_sizes_of`  (`…AuxGeometry`)
* `ds4_typeI_coeff_of`                          (`…AuxCoeffs`, with `…AuxIntervals`)
* `ds4_decomposition_of`                        (`…AuxDecomp`)
* `ds4_rect_modes_of`                           (`…AuxModes`)
* `ds4_typeI_level_of`                          (`…AuxLevel`)
* `ds4_typeI_mass_of`                           (this file)
-/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (eps_pos one_lt_x one_le_L bmin_ge_one)
open private upper_subset_grid average_squared from Goldbach.SieveRangePieces

theorem ds4_typeI_mass_of : ds4_typeI_mass := by
  intro τ hτ plus p₃
  let p := p₃.primeSide
  have heps := eps_pos p
  obtain ⟨Xt, _, ht⟩ := ds4_typeI_level_of τ hτ plus p₃
  obtain ⟨Xe, _, he⟩ := sr_level_energy_of (srEps p) heps
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of 2 (srEps p) 10 heps
  refine ⟨max Xt (max Xe Xl), by omega, ?_⟩
  intro X hX A hA hAY
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  let U := srUpper X A (srBmin X p)
  let S := x X ^ (ds4Level + srR p)
  let E := x X ^ srEps p
  let R := x X ^ (ds4Theta + 2 * srR p) / m A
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
  have hsquare : S ^ 2 = x X ^ (1 + (ds4Theta + 2 * srR p)) := by
    dsimp only [S]
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    norm_num [ds4Level, ds4Theta]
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
      apply average_squared U (ds4TypeI τ plus X p₃) E S
      intro k hk
      exact ht X (by omega) k (upper_subset_grid X A _ hk) (mem_filter.mp hk).2
    _ ≤ 2 * E ^ 2 * ((x X ^ (1 + srEps p) / srEta X ^ 2) * R +
        (x X ^ (1 + srEps p) / srEta X ^ 2) * T) :=
      mul_le_mul_of_nonneg_left (add_le_add hconstant (he X (by omega) A hA hAY _ hB1))
        (by positivity)
    _ = ((2 / srEta X ^ 2) * x X ^ (1 + 3 * srEps p)) * (R + T) := by
      rw [← hpow]
      ring
    _ ≤ x X ^ (1 + 4 * srEps p) * (R + T) := mul_le_mul_of_nonneg_right hfinal hRT
    _ = _ := by dsimp only [R, T]; ring

end
end Goldbach
