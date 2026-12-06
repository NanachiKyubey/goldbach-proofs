import Goldbach.DoubleSieve6GapModel
import Goldbach.DoubleSieve6VarianceBoxSum
import Goldbach.DoubleSieve6MeanBoxMass
import Goldbach.DoubleSieve6PiecesRamps
import Batteries.Tactic.OpenPrivate

/-! Stage 2B assembled for every finite symmetric certificate. -/

namespace Goldbach.DS6

open Finset DS5Plan
open scoped Classical

noncomputable section

open private guardSlot from Goldbach.DoubleSieve6GapGuard

private def Witness.branchSlot (w : Witness) (i : w.GuardedIndex) : Slot :=
  match i with
  | .inl j => (w.termAt j).slot
  | .inr b => guardSlot b

private abbrev Witness.wholeGrid (w : Witness) (i : w.GuardedIndex) : Grid :=
  w.gridIn (w.branchSlot i).other

private theorem witness_grid_valid {w : Witness} (hc : Certificate w) (s : Slot) :
    (w.gridIn s).Valid w.exponent := by
  cases s
  · exact hc.leftGrid
  · exact hc.rightGrid

private theorem witness_grid_range {w : Witness} (hc : Certificate w) (s : Slot) :
    1 / 8 < (w.gridIn s).roughLayout.cutoff ∧ (w.gridIn s).roughLayout.cutoff < 1 / 7 := by
  rw [Grid.roughLayout_cutoff, (witness_grid_valid hc s).exponent_eq]
  have hl : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := Rat.cast_lt.mpr hc.range.1
  have hr : (w.exponent : ℝ) < ((1 / 7 : ℚ) : ℝ) := Rat.cast_lt.mpr hc.range.2
  norm_num at hl hr ⊢
  exact ⟨hl, hr⟩

private theorem witness_whole_nonneg {w : Witness} (hc : Certificate w) (j : w.Index) :
    ∀ u, 0 ≤ (w.termAt j).scoreIn (w.termAt j).slot.other u := by
  have h := (witness_terms_realizable hc (w.termAt j) (List.get_mem _ _)).whole_nonneg
  cases hs : (w.termAt j).slot
  · rw [hs] at h
    simpa only [Term.scoreIn, hs, Slot.other] using h
  · rw [hs] at h
    simpa only [Term.scoreIn, hs, Slot.other] using h

private def Witness.boxLabels (w : Witness) (hc : Certificate w) (J : ℕ) (i : w.GuardedIndex) :
    BoxLabels J :=
  match i with
  | .inl j => BoxLabels.boxed (w.wholeGrid (.inl j))
      ((w.termAt j).scoreIn (w.termAt j).slot.other) (witness_whole_nonneg hc j)
  | .inr b => BoxLabels.boundary J (w.wholeGrid (.inr b))

private def Witness.wholeFactor (H : DirichletLZerosOnLine) (w : Witness) (hc : Certificate w)
    {J : ℕ} (hJ : 0 < J) (i : w.GuardedIndex) :
    WholeFactor (w.branchSlot i).other (w.wholeGrid i).roughLayout.cutoff :=
  let hr := witness_grid_range hc (w.branchSlot i).other
  (w.boxLabels hc J i).wholeFactor H (w.branchSlot i).other hJ hr.1 hr.2

/-- The exact continuous profile of each residual or marked whole factor. -/
def Witness.guardedProfiles (H : DirichletLZerosOnLine) (w : Witness) (hc : Certificate w)
    {J : ℕ} (hJ : 0 < J) (i : w.GuardedIndex) : DSWeight :=
  (w.wholeFactor H hc hJ i).profile

private theorem witness_whole_typeScore {w : Witness} (hc : Certificate w) (J : ℕ) (i : w.GuardedIndex) :
    (w.boxLabels hc J i).typeScore = w.wholeTypeScore J i := by
  cases i
  · exact BoxLabels.boxed_typeScore _ _ _
  · exact BoxLabels.boundary_typeScore _ _

private theorem witness_whole_mass (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    {J : ℕ} (hJ : 0 < J) (i : w.GuardedIndex) :
    (w.wholeFactor H hc hJ i).mass = typeMean w.exponent (w.wholeTypeScore J i) := by
  dsimp only [Witness.wholeFactor]
  rw [BoxLabels.wholeFactor_mass]
  exact ((w.boxLabels hc J i).mass_sum (witness_grid_valid hc (w.branchSlot i).other)
      hc.range.1 hc.range.2 hJ).trans (congrArg (typeMean w.exponent) (witness_whole_typeScore hc J i))

private theorem witness_whole_eq (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    {J : ℕ} (hJ : 0 < J) (l r : w.Index → ℝ) (i : w.GuardedIndex) :
    (w.guardedBranches J l r (w.guardedProfiles H hc hJ) i).whole = (w.wholeFactor H hc hJ i).weight := by
  have ht : (w.wholeGrid i).roughLayout.cutoff = (w.exponent : ℝ) := by
    rw [Grid.roughLayout_cutoff, (witness_grid_valid hc (w.branchSlot i).other).exponent_eq]
  funext X n
  change _ = (w.boxLabels hc J i).weight (w.branchSlot i).other (w.wholeGrid i).roughLayout.cutoff X n
  rw [ht]
  cases i with
  | inl j => rfl
  | inr b =>
    let g := w.gridIn (guardSlot b).other
    have he : (if arithmeticBoundary g J X n then (1 : ℝ) else 0) =
        (BoxLabels.boundary J g).arithmeticScore X n := by
      by_cases hp : n.Prime
      · simp [arithmeticBoundary, BoxLabels.arithmeticScore, BoxLabels.boundary, hp]
      · by_cases hM : cellMarked g (arithmeticCell J X n) <;>
          simp [arithmeticBoundary, BoxLabels.arithmeticScore, BoxLabels.boundary, hp, hM]
    change _ * (if arithmeticBoundary g J X n then (1 : ℝ) else 0) =
      _ * (BoxLabels.boundary J g).arithmeticScore X n
    rw [he]
    rfl

/-- All whole inputs use the exact physical factors and the same centered
transforms that the range theorem receives. -/
theorem guarded_wholeInputs (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    {J : ℕ} (hJ : 0 < J) (l r : w.Index → ℝ) (i : w.GuardedIndex) :
    let ρ := w.guardedProfiles H hc hJ
    let b := w.guardedBranches J l r ρ i
    ProfileRegular (ρ i) ∧ UniformProfile (ρ i) (commonCutoff b.slot.other)
      (typeMean w.exponent (w.wholeTypeScore J i)) ∧
      ∀ p : RangeParams, WholeOK (b.wholeTransform p.primeSide) b.stepTransform p := by
  let ρ := w.guardedProfiles H hc hJ
  let b := w.guardedBranches J l r ρ i
  let U := w.wholeFactor H hc hJ i
  have hs : b.slot = w.branchSlot i := by cases i <;> rfl
  have hρ : b.profile = U.profile := by cases i <;> rfl
  have hm : U.mass = typeMean w.exponent (w.wholeTypeScore J i) := witness_whole_mass H hc hJ i
  refine ⟨U.regular, ?_, fun p => ?_⟩
  · change UniformProfile U.profile (commonCutoff b.slot.other) (typeMean w.exponent (w.wholeTypeScore J i))
    rw [hs, ← hm]
    exact U.uniform
  · exact U.wholeOK (witness_grid_range hc (w.branchSlot i).other).1.le b p
      (witness_whole_eq H hc hJ l r i) hρ

private theorem guarded_decomposed_table {w : Witness} (hc : Certificate w)
    (J : ℕ) (l r : w.Index → ℝ) (ρ : w.GuardedIndex → DSWeight) (i : w.GuardedIndex) :
    let b := w.guardedBranches J l r ρ i
    ∃ D : Table, D.Valid ∧ b.decomposed =
      rampedWeight b.slot (Pieces.sharpWeight (w.gridIn b.slot) D (w.exponent : ℝ) b.slot.ends) := by
  cases i with
  | inl j =>
    let e := w.termAt j
    obtain ⟨D, hD, hScore⟩ := (witness_terms_realizable hc e (List.get_mem _ _)).decomposed
    have he : e.scoreIn e.slot = D.score (w.gridIn e.slot) := by
      cases hs : e.slot
      · rw [hs] at hScore
        simpa only [hs, Term.scoreIn, Witness.gridIn] using hScore
      · rw [hs] at hScore
        simpa only [hs, Term.scoreIn, Witness.gridIn] using hScore
    refine ⟨D, hD, ?_⟩
    change rampedWeight e.slot (sharpScore e.slot (w.exponent : ℝ) (e.scoreIn e.slot)) = _
    rw [he, sharpScore_eq_table]
    rfl
  | inr b =>
    let s := guardSlot b
    refine ⟨roughTable, roughTable_valid, ?_⟩
    change rampedWeight s (sharpScore s (w.exponent : ℝ) (fun _ => 1)) =
      rampedWeight s (Pieces.sharpWeight (w.gridIn s) roughTable (w.exponent : ℝ) s.ends)
    rw [← sharpScore_eq_table, roughTable_score]

/-- The ramped sharp table in the model is the precise weight used by the
decomposition's layer-cake theorem. -/
theorem ramped_sharpWeight_eq_rampWeight (g : Grid) (D : Table) (t : ℝ) (s : Slot) :
    rampedWeight s (Pieces.sharpWeight g D t s.ends) = Pieces.rampWeight g D t s := by
  funext X n
  by_cases hw : commonCutoff s X n = 0
  · simp [rampedWeight, Pieces.rampWeight, hw]
  have hX : 0 < X := by
    by_contra! h
    have h0 : X = 0 := by omega
    subst X
    apply hw
    cases s <;> norm_num [commonCutoff, trapezoid, x]
  have hs := (support_iff_ends s X n).mp (cutoff_support s hX hw)
  have he : Pieces.outputTest (s.ends X) n ↔ 1 < n := by
    change ((1 : ℝ) < n ∧ (s.ends X).1 < (n : ℝ) ∧ (n : ℝ) ≤ (s.ends X).2) ↔ 1 < n
    rw [and_iff_left hs]
    exact Nat.one_lt_cast
  simp only [rampedWeight, Pieces.sharpWeight, Pieces.rampWeight, he]
  exact mul_comm _ _

/-- The model and whole side of the symmetric join, with a valid sharp table
for every decomposed factor of the same branch family. -/
theorem witness_stage2B (H : DirichletLZerosOnLine) (w : Witness) (hc : Certificate w) :
    ∃ B : w.GuardedIndex → Branch, physicalComparison B ∧
      (∀ i, ∃ D : Table, D.Valid ∧ (B i).decomposed =
        Pieces.rampWeight (w.gridIn (B i).slot) D (w.exponent : ℝ) (B i).slot) ∧
      ∀ p : RangeParams,
        modelLowerBound B p.primeSide ((w.margin : ℝ) / 8) ∧
        centeredGap B p.primeSide ((w.margin : ℝ) / 8) ∧
        ∀ i, WholeOK ((B i).wholeTransform p.primeSide) (B i).stepTransform p := by
  have hReal (i : w.Index) : TermRealizable w.leftGrid w.rightGrid (w.termAt i) :=
    witness_terms_realizable hc _ (List.get_mem _ _)
  have hL (i : w.Index) : ∃ B, ScoreBound (w.termAt i).left B :=
    ChamberScore.bounded (g := w.leftGrid) (hReal i).left
  have hR (i : w.Index) : ∃ B, ScoreBound (w.termAt i).right B :=
    ChamberScore.bounded (g := w.rightGrid) (hReal i).right
  choose l hl using hL
  choose r hr using hR
  obtain ⟨J, hJ, hPrice⟩ := witness_mesh_exists hc l r (fun i => (hl i).1) (fun i => (hr i).1)
  let ρ := w.guardedProfiles H hc hJ
  let B := w.guardedBranches J l r ρ
  have hComparison : physicalComparison B := guarded_physicalComparison w hc hJ l r ρ hl hr
  have hWhole (i : w.GuardedIndex) := guarded_wholeInputs H hc hJ l r i
  refine ⟨B, hComparison, ?_, fun p => ?_⟩
  · intro i
    obtain ⟨D, hD, hWeight⟩ := guarded_decomposed_table hc J l r ρ i
    exact ⟨D, hD, hWeight.trans (ramped_sharpWeight_eq_rampWeight _ _ _ _)⟩
  · have hModel := guarded_modelLowerBound H hc p.primeSide p.nu_eq hJ l r ρ hl hr hPrice
      (fun i => ⟨(hWhole i).1, (hWhole i).2.1⟩)
    exact ⟨hModel, ds6_centered_gap_of _ _ _ hComparison hModel, fun i => (hWhole i).2.2 p⟩

end

end Goldbach.DS6
