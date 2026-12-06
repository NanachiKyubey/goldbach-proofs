import Goldbach.DoubleSieve7GapGuard
import Goldbach.DoubleSieve6VarianceBoxSum
import Goldbach.DoubleSieve6MeanBoxMass
import Batteries.Tactic.OpenPrivate

/-! Signed model means for the exact trimmed and boxed branches. -/

namespace Goldbach.DS7

open Finset DS6 DS5Plan
open scoped Classical

noncomputable section

open private sum_terms guardSlot from Goldbach.DoubleSieve6GapGuard

private theorem exponent_pos {w : Witness} (hc : Certificate w) : 0 < (w.exponent : ℝ) :=
  (by norm_num : (0 : ℝ) < 1 / 8).trans hc.eighth_lt

def boundaryPrice (w : Witness) (J : ℕ) (l r : w.Index → ℝ) : ℝ :=
  let U := typeMean w.exponent (fun _ => 1)
  let bL := typeMean w.exponent (boundaryScore (guardGrid w.leftGrid) J)
  let bR := typeMean w.exponent (boundaryScore (guardGrid w.rightGrid) J)
  (2 * tensorBudget (fun i => (w.termAt i).coefficient) l r + w.guardConstant l r) *
    boundaryMass U U bL bR

theorem witness_mesh_exists {w : Witness} (hc : Certificate w)
    (l r : w.Index → ℝ) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i) :
    ∃ J : ℕ, 0 < J ∧ boundaryPrice w J l r ≤ allowance := by
  let A := tensorBudget (fun i => (w.termAt i).coefficient) l r
  let C := w.guardConstant l r
  let U := typeMean w.exponent (fun _ => 1)
  let gL := guardGrid w.leftGrid
  let gR := guardGrid w.rightGrid
  let K := (2 * A + C) * (boundaryBudget gL * U + U * boundaryBudget gR)
  have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hl i) (hr i))
  have hC : 0 ≤ C := by dsimp [C, Witness.guardConstant, boundaryConstant]; linarith
  have hU : 0 ≤ U := typeMean_nonneg _ (fun _ => zero_le_one) (exponent_pos hc)
  have hallow : 0 < allowance := by unfold allowance; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 1 (K / allowance))
  have hJ₀ : 0 < J := Nat.cast_pos.mp (zero_lt_one.trans_le ((le_max_left ..).trans hJ.le))
  have hJr : (0 : ℝ) < J := Nat.cast_pos.mpr hJ₀
  refine ⟨J, hJ₀, ?_⟩
  have hL := boundaryMean_le (guardGrid_valid hc.leftGrid hc.le_sixth) hc.range.1 hc.range.2 hJ₀
  have hR := boundaryMean_le (guardGrid_valid hc.rightGrid hc.le_sixth) hc.range.1 hc.range.2 hJ₀
  calc
    _ ≤ (2 * A + C) * ((boundaryBudget gL / (J : ℝ)) * U +
        U * (boundaryBudget gR / (J : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hL hU) (mul_le_mul_of_nonneg_left hR hU)) (by positivity)
    _ = K / (J : ℝ) := by dsimp [K]; ring
    _ ≤ allowance := (div_le_iff₀ hJr).mpr (by
      have h := (div_le_iff₀ hallow).mp ((le_max_right ..).trans hJ.le)
      simpa only [mul_comm] using h)

private theorem tensor_mean_change {L R L' R' l r U bL bR : ℝ}
    (hl : 0 ≤ l) (hU : 0 ≤ U)
    (hL : |L| ≤ l * U) (hR' : |R'| ≤ r * U)
    (hDL : |L' - L| ≤ 2 * l * bL) (hDR : |R' - R| ≤ 2 * r * bR) :
    |L' * R' - L * R| ≤ 2 * (l * r) * boundaryMass U U bL bR := by
  rw [show L' * R' - L * R = (L' - L) * R' + L * (R' - R) by ring]
  calc
    _ ≤ |(L' - L) * R'| + |L * (R' - R)| := abs_add_le _ _
    _ ≤ (2 * l * bL) * (r * U) + (l * U) * (2 * r * bR) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hDL hR' (abs_nonneg _) ((abs_nonneg _).trans hDL))
        (mul_le_mul hL hDR (abs_nonneg _) (mul_nonneg hl hU))
    _ = _ := by unfold boundaryMass; ring

private theorem boxed_type_bound {g : DS6.Grid} (J : ℕ) {F : RoughType → ℝ} {B : ℝ}
    (h : ScoreBound F B) :
    TypeBoundedMeasurable (boxedScore g J F) ∧ ScoreBound (boxedScore g J F) B := by
  have hC (k : ℕ) (hk : k ≤ 7) (u : Fin k → ℝ) : |boxedScore g J F (.composite k u)| ≤ B := by
    simp only [boxedScore, cellScore]
    split_ifs
    · exact h.2.2 k hk _
    · simpa using h.1
  exact ⟨⟨B, h.1, fun k hk => ⟨boxedScore_measurable g J k F, hC k hk⟩⟩,
    ⟨h.1, h.2.1, hC⟩⟩

theorem guarded_coefficients {w : Witness} (hc : Certificate w) {J N : ℕ}
    (hJ : 0 < J) (hN : 0 < N) (hCover : ∀ s, TrimCovered (w.gridIn s) J N)
    (l r : w.Index → ℝ) (ρ : w.GuardedIndex → DSWeight)
    (hl : ∀ i, ScoreBound (w.termAt i).left (l i)) (hr : ∀ i, ScoreBound (w.termAt i).right (r i))
    (hd : ∀ i, ScoreBound (decomposedScore hc N (.inl i))
      (match (w.termAt i).slot with | .left => l i | .right => r i))
    (hPrice : boundaryPrice w J l r ≤ allowance) :
    (w.margin : ℝ) ≤ ∑ i, (guardedBranches hc J N l r ρ i).coefficient *
      (typeMean w.exponent (decomposedScore hc N i) * typeMean w.exponent (boxLabels hc J i).typeScore) := by
  let μ := typeMean w.exponent
  let U := μ (fun _ => 1)
  let α (i : w.Index) := (w.termAt i).coefficient
  let L (i : w.Index) := μ (w.termAt i).left
  let R (i : w.Index) := μ (w.termAt i).right
  let B (i : w.Index) := μ (boxLabels hc J (.inl i)).typeScore
  let D (i : w.Index) := μ (decomposedScore hc N (.inl i))
  let βL := μ (boundaryScore (guardGrid w.leftGrid) J)
  let βR := μ (boundaryScore (guardGrid w.rightGrid) J)
  let mass := boundaryMass U U βL βR
  let C := w.guardConstant l r
  have hU : 0 ≤ U := typeMean_nonneg _ (fun _ => zero_le_one) (exponent_pos hc)
  have hV (s : Slot) : (guardGrid (w.gridIn s)).Valid w.exponent :=
    guardGrid_valid (hc.grid_valid s) hc.le_sixth
  have hAbs {g : DS6.Grid} (hg : g.Valid w.exponent) {f : RoughType → ℝ} {v : ℝ}
      (hf : TypeBoundedMeasurable f) (hv : ScoreBound f v) : |μ f| ≤ v * U :=
    typeMean_abs_le_rough hg hc.range.1 hc.range.2 hf hv.1 hv.2.1 hv.2.2
  have hRow (i : w.Index) : |D i * B i - L i * R i| ≤ 2 * (l i * r i) * mass := by
    have hReal := witness_terms_realizable hc (w.termAt i) (List.get_mem _ _)
    have hD := hd i
    cases hs : (w.termAt i).slot
    · have hOld : (w.termAt i).left = (termTable hc i).score w.leftGrid := by
        simpa only [hs, Term.scoreIn, Witness.gridIn] using (termTable_spec hc i).2
      have hB : (boxLabels hc J (.inl i)).typeScore = boxedScore (guardGrid w.rightGrid) J (w.termAt i).right := by
        simp only [boxLabels, branchSlot, hs, Slot.other, Witness.gridIn, Term.scoreIn, BoxLabels.boxed_typeScore]
      have hT : decomposedScore hc N (.inl i) = (termTable hc i).score (trimGrid N w.leftGrid) := by
        simp only [decomposedScore, branchTable, branchSlot, hs, Witness.gridIn]
      have hOldBound := hl i
      rw [hOld] at hOldBound
      rw [hs, hT] at hD
      have hTrim := trimMean_error hc.leftGrid hc.range.1 hc.range.2 hJ hN (hCover .left)
        (termTable hc i) hOldBound hD
      have hBox := boxedMean_error (hV .right) hc.range.1 hc.range.2 hJ hReal.right (hr i).1 (hr i).2.2
      have hBoxAbs := boxed_type_bound (g := guardGrid w.rightGrid) J (hr i)
      exact tensor_mean_change (hl i).1 hU
        (hAbs (hV .left) (ChamberScore.typeBoundedMeasurable hReal.left) (hl i))
        (by simpa only [B, hB] using hAbs (hV .right) hBoxAbs.1 hBoxAbs.2)
        (by simpa only [D, L, hT, hOld] using hTrim)
        (by simpa only [B, R, hB, μ, βR, Witness.gridIn] using hBox)
    · have hOld : (w.termAt i).right = (termTable hc i).score w.rightGrid := by
        simpa only [hs, Term.scoreIn, Witness.gridIn] using (termTable_spec hc i).2
      have hB : (boxLabels hc J (.inl i)).typeScore = boxedScore (guardGrid w.leftGrid) J (w.termAt i).left := by
        simp only [boxLabels, branchSlot, hs, Slot.other, Witness.gridIn, Term.scoreIn, BoxLabels.boxed_typeScore]
      have hT : decomposedScore hc N (.inl i) = (termTable hc i).score (trimGrid N w.rightGrid) := by
        simp only [decomposedScore, branchTable, branchSlot, hs, Witness.gridIn]
      have hOldBound := hr i
      rw [hOld] at hOldBound
      rw [hs, hT] at hD
      have hTrim := trimMean_error hc.rightGrid hc.range.1 hc.range.2 hJ hN (hCover .right)
        (termTable hc i) hOldBound hD
      have hBox := boxedMean_error (hV .left) hc.range.1 hc.range.2 hJ hReal.left (hl i).1 (hl i).2.2
      have hTrimAbs := hAbs (trimGeometry_valid hN hc.rightGrid hc.le_sixth)
        (ChamberScore.typeBoundedMeasurable (trimGrid_chamberScore hN hc.rightGrid (termTable hc i))) hD
      rw [mul_comm (D i)]
      exact tensor_mean_change (hl i).1 hU
        (hAbs (hV .left) (ChamberScore.typeBoundedMeasurable hReal.left) (hl i))
        (by simpa only [D, hT] using hTrimAbs)
        (by simpa only [B, L, hB, μ, βL, Witness.gridIn] using hBox)
        (by simpa only [D, R, hT, hOld] using hTrim)
  have hDiff : (∑ i, α i * (L i * R i)) - ∑ i, α i * (D i * B i) ≤
      2 * tensorBudget α l r * mass := by
    rw [← sum_sub_distrib, tensorBudget, mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    calc
      _ ≤ |α i * (L i * R i - D i * B i)| := le_abs_self _
      _ = |α i| * |D i * B i - L i * R i| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |α i| * (2 * (l i * r i) * mass) := mul_le_mul_of_nonneg_left (hRow i) (abs_nonneg _)
      _ = _ := by ring
  have hNet : (w.margin : ℝ) ≤ (∑ i, α i * (L i * R i)) - allowance := by
    change _ ≤ (∑ i : w.Index, (fun e => e.coefficient * (μ e.left * μ e.right)) (w.termAt i)) - _
    rw [sum_terms w (fun e => e.coefficient * (μ e.left * μ e.right))]
    exact hc.margin.2
  have hPaid : (w.margin : ℝ) ≤ (∑ i, α i * (D i * B i)) - C * mass := by
    change (2 * tensorBudget α l r + C) * mass ≤ allowance at hPrice
    rw [add_mul] at hPrice
    linarith only [hPrice, hDiff, hNet]
  refine hPaid.trans_eq ?_
  rw [Fintype.sum_sum_type]
  change (∑ i, α i * (D i * B i)) - C * mass = (∑ i, α i * (D i * B i)) + _
  simp only [Fintype.sum_bool, guardedBranches, branchSlot, guardSlot, decomposedScore, branchTable,
    boxLabels, Slot.other, Witness.gridIn, Bool.false_eq_true, if_false, if_true, roughTable_score,
    BoxLabels.boundary_typeScore, mass, boundaryMass, U, βL, βR, C]
  ring

private theorem whole_range {w : Witness} (hc : Certificate w) (s : Slot) :
    1 / 8 < (guardGrid (w.gridIn s)).roughLayout.cutoff ∧
      (guardGrid (w.gridIn s)).roughLayout.cutoff < 1 / 7 := by
  rw [DS6.Grid.roughLayout_cutoff, (guardGrid_valid (hc.grid_valid s) hc.le_sixth).exponent_eq]
  have h : (w.exponent : ℝ) < ((1 / 7 : ℚ) : ℝ) := Rat.cast_lt.mpr hc.range.2
  exact ⟨hc.eighth_lt, by simpa using h⟩

private def wholeFactor (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    {J : ℕ} (hJ : 0 < J) (i : w.GuardedIndex) :
    WholeFactor (branchSlot w i).other (guardGrid (w.gridIn (branchSlot w i).other)).roughLayout.cutoff :=
  let hs := whole_range hc (branchSlot w i).other
  (boxLabels hc J i).wholeFactor H (branchSlot w i).other hJ hs.1 hs.2

def guardedProfiles (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    {J : ℕ} (hJ : 0 < J) (i : w.GuardedIndex) : DSWeight :=
  (wholeFactor H hc hJ i).profile

theorem guarded_wholeInputs (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    {J N : ℕ} (hJ : 0 < J) (l r : w.Index → ℝ) (i : w.GuardedIndex) :
    let ρ := guardedProfiles H hc hJ
    let b := guardedBranches hc J N l r ρ i
    ProfileRegular (ρ i) ∧ UniformProfile (ρ i) (commonCutoff b.slot.other)
      (typeMean w.exponent (boxLabels hc J i).typeScore) ∧
      ∀ p : RangeParams, WholeOK (b.wholeTransform p.primeSide) b.stepTransform p := by
  let b := guardedBranches hc J N l r (guardedProfiles H hc hJ) i
  let s := (branchSlot w i).other
  let g := guardGrid (w.gridIn s)
  let U := wholeFactor H hc hJ i
  have hV : g.Valid w.exponent := guardGrid_valid (hc.grid_valid s) hc.le_sixth
  have hρ : b.profile = U.profile := rfl
  have hm : U.mass = typeMean w.exponent (boxLabels hc J i).typeScore := by
    dsimp only [U, wholeFactor]
    rw [BoxLabels.wholeFactor_mass]
    exact (boxLabels hc J i).mass_sum hV hc.range.1 hc.range.2 hJ
  refine ⟨U.regular, ?_, fun p => ?_⟩
  · change UniformProfile U.profile (commonCutoff s) (typeMean w.exponent (boxLabels hc J i).typeScore)
    rw [← hm]
    exact U.uniform
  · have hw : b.whole = U.weight := by
      change (boxLabels hc J i).weight s w.exponent =
        (boxLabels hc J i).weight s g.roughLayout.cutoff
      rw [DS6.Grid.roughLayout_cutoff, hV.exponent_eq]
    exact U.wholeOK (whole_range hc s).1.le b p hw hρ

theorem guarded_modelLowerBound (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    (p : RangeParams) {J N : ℕ} (hJ : 0 < J) (hN : 0 < N)
    (hCover : ∀ s, TrimCovered (w.gridIn s) J N) (l r : w.Index → ℝ)
    (hl : ∀ i, ScoreBound (w.termAt i).left (l i)) (hr : ∀ i, ScoreBound (w.termAt i).right (r i))
    (hd : ∀ i, ScoreBound (decomposedScore hc N (.inl i))
      (match (w.termAt i).slot with | .left => l i | .right => r i))
    (hPrice : boundaryPrice w J l r ≤ allowance) :
    modelLowerBound (guardedBranches hc J N l r (guardedProfiles H hc hJ)) p.primeSide
      ((w.margin : ℝ) / 8) := by
  let ρ := guardedProfiles H hc hJ
  let B := guardedBranches hc J N l r ρ
  let f := decomposedScore hc N
  have hV (i : w.GuardedIndex) : (trimGeometry N (w.gridIn (B i).slot)).Valid w.exponent :=
    trimGeometry_valid hN (hc.grid_valid _) hc.le_sixth
  have hF (i : w.GuardedIndex) : ChamberScore (trimGeometry N (w.gridIn (B i).slot)) (f i) :=
    trimGrid_chamberScore hN (hc.grid_valid _) (branchTable hc i)
  let M (i : w.GuardedIndex) : ModelInput (B i) (w.exponent : ℝ) :=
    { sharp := sharpScore (B i).slot (w.exponent : ℝ) (f i)
      mean := typeMean w.exponent (f i)
      boxedMean := typeMean w.exponent (boxLabels hc J i).typeScore
      decomposed_eq := fun _ _ => rfl
      subinterval := sharpScore_mean H (hV i) hc.range.1 hc.range.2 (hF i) _
      classes := sharpScore_classEstimate (hF i) _ hc.eighth_lt
      regular := (guarded_wholeInputs (N := N) H hc hJ l r i).1
      uniform := (guarded_wholeInputs (N := N) H hc hJ l r i).2.1 }
  have hm : (0 : ℝ) < (w.margin : ℝ) := by exact_mod_cast hc.margin.1
  exact modelLowerBound_of_coefficients H B p.primeSide p.nu_eq hc.eighth_lt hm M
    (guarded_coefficients hc hJ hN hCover l r ρ hl hr hd hPrice)

end

end Goldbach.DS7
