import Goldbach.DoubleSieve7GapModel
import Goldbach.DoubleSieve6GapAssembly

/-! The two trim gates, the two ramps and every physical and model factor
are selected before the common spectral range is applied. -/

namespace Goldbach.DS7

open DS6 Filter
open DS6.Pieces (knotExponent rampWeight)

noncomputable section

theorem witness_stage2B (H : DirichletLZerosOnLine) (w : Witness) (hc : Certificate w) :
    ∃ (N : ℕ) (Δ : ℝ) (B : w.GuardedIndex → Branch), 0 < N ∧ 0 < Δ ∧
      (∀ s, knotExponent (trimGrid N (w.gridIn s)) (trimGrid N (w.gridIn s)).shortLimit ≤ 1 / 4 - Δ) ∧
      physicalComparison B ∧
      (∀ i, ∃ D : Table, D.Valid ∧ (B i).decomposed =
        rampWeight (trimGrid N (w.gridIn (B i).slot)) D (w.exponent : ℝ) (B i).slot) ∧
      ∀ p : RangeParams, modelLowerBound B p.primeSide ((w.margin : ℝ) / 8) ∧
        centeredGap B p.primeSide ((w.margin : ℝ) / 8) ∧
        ∀ i, WholeOK ((B i).wholeTransform p.primeSide) (B i).stepTransform p := by
  obtain ⟨l, r, hl, hr, hd⟩ := choose_scoreBounds hc
  obtain ⟨J, hJ, hPrice⟩ := witness_mesh_exists hc l r (fun i => (hl i).1) (fun i => (hr i).1)
  obtain ⟨N, hN', hL, hR⟩ := ((eventually_gt_atTop (1 : ℕ)).and
    ((eventually_trimCovered hc.leftGrid.denominator_pos J).and
      (eventually_trimCovered hc.rightGrid.denominator_pos J))).exists
  have hN : 0 < N := by omega
  have hCover (s : Slot) : TrimCovered (w.gridIn s) J N := by cases s <;> assumption
  let cut (s : Slot) := knotExponent (trimGrid N (w.gridIn s)) (trimGrid N (w.gridIn s)).shortLimit
  have hcut (s : Slot) : cut s < 1 / 4 := trimGrid_short_lt_quarter hN (hc.grid_valid s)
  let Δ := min (1 / 4 - cut .left) (1 / 4 - cut .right)
  have hΔ : 0 < Δ := lt_min (sub_pos.mpr (hcut .left)) (sub_pos.mpr (hcut .right))
  have hCap (s : Slot) : cut s ≤ 1 / 4 - Δ := by
    cases s
    · have h : Δ ≤ 1 / 4 - cut .left := min_le_left _ _
      linarith
    · have h : Δ ≤ 1 / 4 - cut .right := min_le_right _ _
      linarith
  let ρ := guardedProfiles H hc hJ
  let B := guardedBranches hc J N l r ρ
  have hPhysical : physicalComparison B := guarded_physicalComparison hc hJ hN hCover l r ρ hl hr (hd N)
  refine ⟨N, Δ, B, hN, hΔ, hCap, hPhysical, ?_, fun p => ?_⟩
  · intro i
    refine ⟨branchTable hc i, branchTable_valid hc i, ?_⟩
    let s := (B i).slot
    let g := trimGrid N (w.gridIn s)
    change rampedWeight s (sharpScore s (w.exponent : ℝ) ((branchTable hc i).score g)) =
      rampWeight g (branchTable hc i) (w.exponent : ℝ) s
    rw [sharpScore_eq_table, ramped_sharpWeight_eq_rampWeight]
  · have hModel := guarded_modelLowerBound H hc p hJ hN hCover l r hl hr (hd N) hPrice
    exact ⟨hModel, ds6_centered_gap_of B p.primeSide _ hPhysical hModel,
      fun i => (guarded_wholeInputs (N := N) H hc hJ l r i).2.2 p⟩

end

end Goldbach.DS7
