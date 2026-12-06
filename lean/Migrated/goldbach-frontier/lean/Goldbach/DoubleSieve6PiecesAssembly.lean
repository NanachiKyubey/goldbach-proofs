import Goldbach.DoubleSieve6PiecesPairStopped
import Goldbach.DoubleSieve6Range

/-! Assemble the column decompositions at one selected range. The remaining
bare grid input refers exactly to the frozen two-prefix polynomial. -/

namespace Goldbach.DS6.Pieces

open Finset
open scoped Classical

noncomputable section

private def columnTuples (g : Grid) (D : Table) (X k : ℕ) :
    Finset ((ℕ × Entry D) ⊕ PairStopIndex) :=
  (singleStopTuples D X k).disjSum (pairStopTuples g X k)

private def columnData (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (X k : ℕ) : (ℕ × Entry D) ⊕ PairStopIndex → DS5Pieces.StoppedInterval :=
  Sum.elim (singleStopData g D p I X k) (pairStopData g D p I X k)

private theorem column_modes (g : Grid) (D : Table) (hD : D.Valid) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) :
    Modes (stoppedRectangles p (columnTuples g D) (columnData g D p I)) (stoppedBoxes p) p := by
  apply stoppedRectangles_modes
  · intro X k i _
    cases i <;> exact min_le_right _ _
  · intro ε hε
    obtain ⟨X₁, hX₁, h₁⟩ := singleStopData_budget g D hD p I (ε / 2) (half_pos hε)
    obtain ⟨X₂, _, h₂⟩ := pairStopData_budget g D hD p I (ε / 2) (half_pos hε)
    obtain ⟨X₃, _, h₃⟩ := eventually_scaled_rpow_le 2 (u := 0) (v := ε / 2) (half_pos hε)
    refine ⟨max X₁ (max X₂ X₃), by omega, fun X hX k => ?_⟩
    have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x (show 3 ≤ X by omega))
    simp only [columnTuples, sum_disjSum, columnData, Sum.elim_inl, Sum.elim_inr]
    calc
      _ ≤ x X ^ (ε / 2) + x X ^ (ε / 2) := add_le_add (h₁ X (by omega) k) (h₂ X (by omega) k)
      _ = 2 * x X ^ (ε / 2) := by ring
      _ ≤ x X ^ (ε / 2) * x X ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right (by simpa using h₃ X (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx, add_halves]

private theorem stopped_rectangle_add (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (X : ℕ) (b : ℕ × ℕ) (α : ℝ) :
    stoppedRectangles p (columnTuples g D) (columnData g D p I) X b α =
      stoppedRectangles p (singleStopTuples D) (singleStopData g D p I) X b α +
      stoppedRectangles p (pairStopTuples g) (pairStopData g D p I) X b α := by
  simp only [stoppedRectangles, DS5Pieces.stoppedRectangle, columnTuples, sum_disjSum,
    columnData, Sum.elim_inl, Sum.elim_inr, add_mul, sum_add_distrib]
  rfl

theorem fourier_add_weight (W V : DSWeight) (X : ℕ) (α : ℝ) :
    dsWhat (fun X n => W X n + V X n) X α = dsWhat W X α + dsWhat V X α := by
  unfold dsWhat
  rw [show dsWC (fun X n => W X n + V X n) X = fun n => dsWC W X n + dsWC V X n from
    funext (fun n => Complex.ofReal_add _ _), Fourier.expSum_add]

/-- The squareful term contributes with the deletion sign. The remaining
error is the sum of the frozen bare term and its single global wall error. -/
theorem admissible_of_frozen (g : Grid) {t : ℚ} (hV : g.Valid t) (D : Table) (hD : D.Valid)
    (p : RangeParams) (ht : (t : ℝ) = p.t) (hr : 64 * p.r ≤ p.a - p.t)
    (I : ℕ → ℝ × ℝ) (hI : SharpSupport I) (ref : ℕ → ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (href : FreezingReference I ref ξ)
    (hbare : Thin (dsWhat (pairedUnstoppedAt g D p I ref)) p) :
    Admissible (sharpWeight g D p.t I) p := by
  let T := dsWhat (singleUnstopped g D p I)
  let R := stoppedRectangles p (columnTuples g D) (columnData g D p I)
  let W : DSWeight := undeleted g D p.t I
  let Dsq : DSWeight := fun X n => if DS5Plan.squareful X p.t n then -W X n else 0
  let E : TypeSum := fun X α =>
    (dsWhat (pairedUnstoppedAt g D p I ref) X α + dsWhat (freezingError g D p I ref) X α) + dsWhat Dsq X α
  have hdelete : Thin (dsWhat Dsq) p := by
    have hC : 0 < 3 * coefficientBudget D := by positivity [coefficientBudget_pos D]
    apply thin_of_squareful p (fun X n => -W X n) hC 2
    refine ⟨3, le_rfl, fun X hX n hn => ?_⟩
    rw [abs_neg]
    refine (undeleted_abs_le g D hD p.t I hX (mem_Icc.mp hn).1).trans ?_
    gcongr
    exact SieveRangePieces.log_x_le_L hX
  refine ⟨sharpWeight_norm g D hD p.eighth_lt I, T, E, R, stoppedBoxes p, ?_,
    thin_singleUnstopped g D hD p I hV ht hr,
    thin_add p (thin_add p hbare (freezingError_thin g hV.denominator_pos D hD p I ref hξ href))
      hdelete, stoppedBoxes_dim p, column_modes g D hD p I⟩
  refine ⟨3, le_rfl, fun X hX α => ?_⟩
  have ht0 : 0 ≤ p.t := by linarith [p.eighth_lt]
  have hsplit (n : ℕ) : sharpWeight g D p.t I X n =
      singleUnstopped g D p I X n +
        (singleStopped g D p I X n + pairedStopped g D p I X n) +
        ((pairedUnstoppedAt g D p I ref X n + freezingError g D p I ref X n) + Dsq X n) := by
    rw [sharp_eq_undeleted_sub_squareful g D ht0, undeleted, single_prefix_expansion g D p I hX,
      paired_prefix_expansion g D p I hX]
    dsimp only [Dsq, W, freezingError]
    split_ifs
    · rw [undeleted, single_prefix_expansion g D p I hX, paired_prefix_expansion g D p I hX]
      ring
    · ring
  have hswap : dsWhat (sharpWeight g D p.t I) X α =
      dsWhat (fun X n => singleUnstopped g D p I X n +
        (singleStopped g D p I X n + pairedStopped g D p I X n) +
        ((pairedUnstoppedAt g D p I ref X n + freezingError g D p I ref X n) + Dsq X n)) X α := by
    unfold dsWhat dsWC
    congr 1
    exact funext (fun n => congrArg Complex.ofReal (hsplit n))
  rw [hswap, fourier_add_weight, fourier_add_weight, fourier_add_weight, fourier_add_weight,
    fourier_add_weight, singleStopped_fourier g D p I hI hX, pairStopped_fourier g D p I hI hX]
  simp only [T, E, R, stopped_rectangle_add, sum_add_distrib]

end

end Goldbach.DS6.Pieces
