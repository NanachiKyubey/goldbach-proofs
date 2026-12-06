import Goldbach.DoubleSieve7PieceBins
import Goldbach.DoubleSieve7PieceFrozen
import Goldbach.DoubleSieve6Pieces
import Batteries.Tactic.OpenPrivate

/-! The spectral input supplies sharp and ramp branch bounds at one common
range record for both slots. -/

namespace Goldbach.DS7.Pieces

open Finset DS6 DS6.Pieces
open scoped Classical

noncomputable section

open private columnTuples columnData column_modes stopped_rectangle_add
  from Goldbach.DoubleSieve6PiecesAssembly

/-- The squareful term contributes with the deletion sign. The remaining
error is the sum of the frozen bare term and its single global wall error. -/
theorem admissible_of_frozen (g : DS6.Grid) {t : ℚ} (hV : (typeIGrid g).Valid t) (D : Table) (hD : D.Valid)
    (p : RangeParams) (ht : (t : ℝ) = p.t) (hr : 64 * p.r ≤ p.a - p.t)
    (I : ℕ → ℝ × ℝ) (hI : SharpSupport I) (ref : ℕ → ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (href : FreezingReference I ref ξ)
    (hbare : Thin (dsWhat (pairedUnstoppedAt g D p I ref)) p) :
    DS6.Admissible (sharpWeight g D p.t I) p := by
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
    thin_singleUnstopped (typeIGrid g) D hD p I hV ht hr,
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


theorem choose_sharp_admissible (hgrid : spectralTypeI2Grid) (hP : PublishedKloostermanBound)
    (H : DirichletLZerosOnLine) {t : ℚ} {a Δ : ℝ} (ht : 1 / 8 < (t : ℝ))
    (ha : (t : ℝ) < a) (ha' : a < 1 / 6) (hΔ : 0 < Δ) :
    ∃ p : RangeParams, p.t = (t : ℝ) ∧ p.a = a ∧
      ∀ (g : DS6.Grid) (D : Table) (I : ℕ → ℝ × ℝ),
        (typeIGrid g).Valid t → knotExponent g g.shortLimit ≤ 1 / 4 - Δ →
        D.Valid → SharpSupport I → DS6.Admissible (sharpWeight g D p.t I) p := by
  obtain ⟨p, δ, C, hpt, hpa, hδ, hC, hr, htrim, hsave, hgrid'⟩ :=
    choose_record hgrid hP H ht ha ha' hΔ
  have hrp : 64 * p.r ≤ p.a - p.t := by rwa [hpa, hpt]
  refine ⟨p, hpt, hpa, fun g D I hV hCap hD hI => ?_⟩
  obtain ⟨β, hβ, _⟩ := movingWalls_lt_one g
  obtain ⟨ξ, hξ, _, _, hbudget⟩ := choose_mesh p hδ hsave hβ
  obtain ⟨M⟩ := choose_output_mesh I hξ hI
  have href := M.freezingReference hξ (fun X hX => ⟨(hI X hX).1, (hI X hX).2.2⟩)
  apply admissible_of_frozen g hV D hD p hpt.symm hrp I hI M.reference hξ href
  obtain ⟨d, B, hd, hB, X₁, hX₁, hthin⟩ := frozenFourier_thin hI M g hV.denominator_pos D hD p
    hΔ hCap htrim hC hbudget hgrid'
  obtain ⟨X₂, _, heq⟩ := frozenFourier_eq M hI g D p
  refine ⟨d, B, hd, hB, max X₁ X₂, by omega, fun X hX A hA => ?_⟩
  rw [funext (heq X (by omega))]
  exact hthin X (by omega) A hA

theorem choose_ramp_branches (hgrid : spectralTypeI2Grid) (hP : PublishedKloostermanBound)
    (H : DirichletLZerosOnLine) {t : ℚ} {a Δ : ℝ} (ht : 1 / 8 < (t : ℝ))
    (ha : (t : ℝ) < a) (ha' : a < 1 / 6) (hΔ : 0 < Δ) :
    ∃ p : RangeParams, p.t = (t : ℝ) ∧ p.a = a ∧
      ∀ (b : Branch) (g : DS6.Grid) (D : Table), (typeIGrid g).Valid t →
        knotExponent g g.shortLimit ≤ 1 / 4 - Δ → D.Valid →
        b.decomposed = rampWeight g D p.t b.slot →
        WholeOK (b.wholeTransform p.primeSide) b.stepTransform p → branchBound b p.primeSide a := by
  obtain ⟨p, hpt, hpa, hsharp⟩ := choose_sharp_admissible hgrid hP H ht ha ha' hΔ
  refine ⟨p, hpt, hpa, fun b g D hg hCap hD hweight hWhole => ?_⟩
  rw [← hpa]
  exact branchBound_of_sharp b p g D hweight hWhole (fun I hI => hsharp g D I hg hCap hD hI)

end

end Goldbach.DS7.Pieces
