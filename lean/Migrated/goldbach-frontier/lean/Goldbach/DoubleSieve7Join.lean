import Goldbach.DoubleSieve7Gap
import Goldbach.DoubleSieve7Piece
import Goldbach.DoubleSieve6Closing

/-! Cardinality conclusion from the quarter-valid certificate and the
grid form of Theorem 1. -/

namespace Goldbach.DS7

open Finset DS6
open SieveRangeClosing (one_le_x)

theorem target_of_certificate (hgrid : spectralTypeI2Grid) (hP : PublishedKloostermanBound)
    (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    (θ : ℝ) (hθ : (w.exponent : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  have ht : (w.exponent : ℝ) < 1 / 6 := by
    have h : w.exponent < (1 / 6 : ℚ) := hc.range.2.trans (by norm_num)
    have h' : (w.exponent : ℝ) < ((1 / 6 : ℚ) : ℝ) := Rat.cast_lt.mpr h
    simpa using h'
  obtain ⟨a, ha, haCap⟩ := exists_between (lt_min hθ ht)
  obtain ⟨haθ, haSixth⟩ := lt_min_iff.mp haCap
  obtain ⟨N, Δ, B, hN, hΔ, hCap, _, hTable, hModel⟩ := witness_stage2B H w hc
  obtain ⟨p, hpt, _, hBranch⟩ := Pieces.choose_ramp_branches hgrid hP H hc.eighth_lt ha haSixth hΔ
  obtain ⟨_, hGap, hWhole⟩ := hModel p
  have hBranches (i : w.GuardedIndex) : branchBound (B i) p.primeSide a := by
    obtain ⟨D, hD, hWeight⟩ := hTable i
    let g := w.gridIn (B i).slot
    exact hBranch (B i) (trimGrid N g) D
      (trimGrid_typeI_valid hN (hc.grid_valid (B i).slot) hc.le_sixth) (hCap _) hD
      (by simpa only [hpt] using hWeight) (hWhole i)
  have hc₀ : 0 < (w.margin : ℝ) / 8 := div_pos (by exact_mod_cast hc.margin.1) (by norm_num)
  obtain ⟨X₀, _, hNo⟩ := ds6_no_subset_of B p.primeSide a _ hc₀ hGap hBranches
  have hCard (X : ℕ) (hX : X₀ ≤ X) : (dsTargetSet X).card < ⌈x X ^ a⌉₊ := by
    by_contra! h
    obtain ⟨A, hA, hSize⟩ := exists_subset_card_eq h
    exact hNo X hX A ⟨hA, hSize⟩
  obtain ⟨C, hC, hBound⟩ := ds5_cover_of a X₀ (by linarith [hc.eighth_lt]) hCard
  refine ⟨C, hC, fun X hX => (hBound X hX).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) haθ.le) hC.le

end Goldbach.DS7
