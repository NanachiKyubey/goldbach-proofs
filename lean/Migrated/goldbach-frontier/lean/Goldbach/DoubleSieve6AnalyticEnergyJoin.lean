import Goldbach.DoubleSieve6AnalyticEnergyPieces
import Goldbach.DoubleSieve6GapAssembly
import Batteries.Tactic.OpenPrivate

/-! Apply the guarded comparison and the effective-size branch bounds to
the same finite family. -/

namespace Goldbach

open DS6
open scoped Classical

open private guarded_decomposed_table from Goldbach.DoubleSieve6GapAssembly

/-- The hereditary energy bound at any positive slack over a certified cutoff. -/
theorem ds6_energy_of_certificate {w : Witness} (hc : Certificate w) (H : DirichletLZerosOnLine)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((w.exponent : ℝ) + ε)) := by
  have htCast : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := Rat.cast_lt.mpr hc.range.1
  have ht : (1 / 8 : ℝ) < (w.exponent : ℝ) := by simpa using htCast
  have hCapCast : (w.exponent : ℝ) < ((1 / 7 : ℚ) : ℝ) := Rat.cast_lt.mpr hc.range.2
  have hCap : (w.exponent : ℝ) < 1 / 6 := by norm_num at hCapCast ⊢; linarith
  obtain ⟨a, ha, hUpper⟩ := exists_between (lt_min (lt_add_of_pos_right _ hε) hCap)
  obtain ⟨hSlack, haSixth⟩ := lt_min_iff.mp hUpper
  obtain ⟨p, hpt, hpa, hSharp⟩ := Pieces.choose_energy_sharp_admissible H k hk ht ha haSixth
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
  have hWhole (i : w.GuardedIndex) := guarded_wholeInputs H hc hJ l r i
  have hPhysical : physicalComparison B := guarded_physicalComparison w hc hJ l r ρ hl hr
  have hModel := guarded_modelLowerBound H hc p.primeSide p.nu_eq hJ l r ρ hl hr hPrice
    (fun i => ⟨(hWhole i).1, (hWhole i).2.1⟩)
  have hMargin : (0 : ℝ) < (w.margin : ℝ) := Rat.cast_pos.mpr hc.margin.1
  have hGap := ds6_centered_gap_of B p.primeSide _ hPhysical hModel
  have hGrid (s : Slot) : (w.gridIn s).Valid w.exponent := by
    cases s
    · exact hc.leftGrid
    · exact hc.rightGrid
  refine energy_of_branchBounds B p.primeSide (a := a) (by linarith) hSlack hk
    (div_pos hMargin (by norm_num)) hGap ?_
  intro i
  obtain ⟨D, hD, hWeight⟩ := guarded_decomposed_table hc J l r ρ i
  let b := B i
  have hw : b.decomposed = Pieces.rampWeight (w.gridIn b.slot) D p.t b.slot := by
    rw [hpt, ← ramped_sharpWeight_eq_rampWeight]
    exact hWeight
  have hProfile : b.profile = ρ i := by cases i <;> rfl
  have hReg : DS5Plan.ProfileRegular b.profile := hProfile.symm ▸ (hWhole i).1
  rw [← hpa]
  exact Pieces.energy_branch_of_sharp b p _ D k hk hw ((hWhole i).2.2 p) hReg
    (fun I hI => hSharp _ D I (hGrid b.slot) hD hI)

/-- The two-fold additive energy of every subset of the exceptional set. -/
theorem ds6_energy_two_of_certificate {w : Witness} (hc : Certificate w) (H : DirichletLZerosOnLine)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((w.exponent : ℝ) + ε)) :=
  ds6_energy_of_certificate hc H 2 (by norm_num) ε hε

/-- The cardinality consequence for any subset with the given upper energy bound. -/
theorem ds6_small_energy_of_certificate {w : Witness} (hc : Certificate w) (H : DirichletLZerosOnLine)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((w.exponent : ℝ) + ε) :=
  small_energy_of_energy hk (ds6_energy_of_certificate hc H k hk ε hε)

end Goldbach
