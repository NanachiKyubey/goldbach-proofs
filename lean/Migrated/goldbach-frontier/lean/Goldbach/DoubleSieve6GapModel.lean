import Goldbach.DoubleSieve6GapGuard
import Goldbach.DoubleSieve6MeanBoundary
import Batteries.Tactic.OpenPrivate

/-! The signed model price of the exact guarded branch family. -/

namespace Goldbach.DS6

open Finset
open scoped Classical

noncomputable section

open private guardSlot sum_terms from Goldbach.DoubleSieve6GapGuard

def Witness.decomposedScore (w : Witness) (i : w.GuardedIndex) : RoughType → ℝ :=
  match i with
  | .inl j => (w.termAt j).scoreIn (w.termAt j).slot
  | .inr _ => fun _ => 1

def Witness.wholeTypeScore (w : Witness) (J : ℕ) (i : w.GuardedIndex) : RoughType → ℝ :=
  match i with
  | .inl j =>
    let e := w.termAt j
    boxedScore (w.gridIn e.slot.other) J (e.scoreIn e.slot.other)
  | .inr b => boundaryScore (w.gridIn (guardSlot b).other) J

def Witness.boundaryPrice (w : Witness) (J : ℕ) (l r : w.Index → ℝ) : ℝ :=
  let U := typeMean w.exponent (fun _ => 1)
  let bL := typeMean w.exponent (boundaryScore w.leftGrid J)
  let bR := typeMean w.exponent (boundaryScore w.rightGrid J)
  (2 * tensorBudget (fun i => (w.termAt i).coefficient) l r + w.guardConstant l r) *
    boundaryMass U U bL bR

private theorem exponent_pos {w : Witness} (hc : Certificate w) : 0 < (w.exponent : ℝ) := by
  have h := (by norm_num : (0 : ℚ) < 1 / 8).trans hc.range.1
  exact_mod_cast h

private theorem boundaryScore_nonneg (g : Grid) (J : ℕ) (u : RoughType) :
    0 ≤ boundaryScore g J u := by
  cases u
  · rfl
  · simp only [boundaryScore]
    split_ifs <;> norm_num

/-- A fixed fine mesh pays the corrected full-tensor guard and both changes
of labels from the single allowance of the certificate. -/
theorem witness_mesh_exists {w : Witness} (hc : Certificate w)
    (l r : w.Index → ℝ) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i) :
    ∃ J : ℕ, 0 < J ∧ w.boundaryPrice J l r ≤ allowance := by
  let A := tensorBudget (fun i => (w.termAt i).coefficient) l r
  let C := w.guardConstant l r
  let U := typeMean w.exponent (fun _ => 1)
  let K := (2 * A + C) * (boundaryBudget w.leftGrid * U + U * boundaryBudget w.rightGrid)
  have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hl i) (hr i))
  have hC : 0 ≤ C := by dsimp [C, Witness.guardConstant, boundaryConstant]; linarith
  have hU : 0 ≤ U := typeMean_nonneg _ (fun _ => zero_le_one) (exponent_pos hc)
  have hallow : 0 < allowance := by unfold allowance; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 1 (K / allowance))
  have hJ₀ : 0 < J := Nat.cast_pos.mp (zero_lt_one.trans_le ((le_max_left ..).trans hJ.le))
  have hJr : (0 : ℝ) < J := Nat.cast_pos.mpr hJ₀
  refine ⟨J, hJ₀, ?_⟩
  have hL := boundaryMean_le hc.leftGrid hc.range.1 hc.range.2 hJ₀
  have hR := boundaryMean_le hc.rightGrid hc.range.1 hc.range.2 hJ₀
  calc
    _ ≤ (2 * A + C) * ((boundaryBudget w.leftGrid / (J : ℝ)) * U +
        U * (boundaryBudget w.rightGrid / (J : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hL hU) (mul_le_mul_of_nonneg_left hR hU)) (by positivity)
    _ = K / (J : ℝ) := by dsimp [K]; ring
    _ ≤ allowance := (div_le_iff₀ hJr).mpr (by
      have h := (div_le_iff₀ hallow).mp ((le_max_right ..).trans hJ.le)
      simpa only [mul_comm] using h)

private theorem guarded_coefficients {w : Witness} (hc : Certificate w) {J : ℕ} (hJ : 0 < J)
    (l r : w.Index → ℝ) (ρ : w.GuardedIndex → DSWeight)
    (hl : ∀ i, ScoreBound (w.termAt i).left (l i)) (hr : ∀ i, ScoreBound (w.termAt i).right (r i))
    (hPrice : w.boundaryPrice J l r ≤ allowance) :
    (w.margin : ℝ) ≤ ∑ i, (w.guardedBranches J l r ρ i).coefficient *
      (typeMean w.exponent (w.decomposedScore i) * typeMean w.exponent (w.wholeTypeScore J i)) := by
  let μ := typeMean w.exponent
  let U := μ (fun _ => 1)
  let α (i : w.Index) := (w.termAt i).coefficient
  let L (i : w.Index) := μ (w.termAt i).left
  let R (i : w.Index) := μ (w.termAt i).right
  let B (i : w.Index) := μ (w.wholeTypeScore J (.inl i))
  let βL := μ (boundaryScore w.leftGrid J)
  let βR := μ (boundaryScore w.rightGrid J)
  let C := w.guardConstant l r
  have hReal (i : w.Index) : TermRealizable w.leftGrid w.rightGrid (w.termAt i) :=
    witness_terms_realizable hc _ (List.get_mem _ _)
  have hU : 0 ≤ U := typeMean_nonneg _ (fun _ => zero_le_one) (exponent_pos hc)
  have hβL : 0 ≤ βL := typeMean_nonneg _ (boundaryScore_nonneg _ _) (exponent_pos hc)
  have hβR : 0 ≤ βR := typeMean_nonneg _ (boundaryScore_nonneg _ _) (exponent_pos hc)
  have hL (i : w.Index) : 0 ≤ l i ∧ |L i| ≤ l i * U :=
    ⟨(hl i).1, typeMean_abs_le_rough hc.leftGrid hc.range.1 hc.range.2
      (ChamberScore.typeBoundedMeasurable (show ChamberScore w.leftGrid (w.termAt i).left from
        fun {_ _ _} => (hReal i).left)) (hl i).1 (hl i).2.1 (hl i).2.2⟩
  have hR (i : w.Index) : 0 ≤ r i ∧ |R i| ≤ r i * U :=
    ⟨(hr i).1, typeMean_abs_le_rough hc.rightGrid hc.range.1 hc.range.2
      (ChamberScore.typeBoundedMeasurable (show ChamberScore w.rightGrid (w.termAt i).right from
        fun {_ _ _} => (hReal i).right)) (hr i).1 (hr i).2.1 (hr i).2.2⟩
  have hBox (i : w.Index) : match (w.termAt i).slot with
      | .left => |B i - R i| ≤ 2 * r i * βR
      | .right => |B i - L i| ≤ 2 * l i * βL := by
    cases hs : (w.termAt i).slot
    · simpa only [B, R, βR, Witness.wholeTypeScore, hs, Slot.other, Term.scoreIn, Witness.gridIn] using
        boxedMean_error hc.rightGrid hc.range.1 hc.range.2 hJ (hReal i).right (hr i).1 (hr i).2.2
    · simpa only [B, L, βL, Witness.wholeTypeScore, hs, Slot.other, Term.scoreIn, Witness.gridIn] using
        boxedMean_error hc.leftGrid hc.range.1 hc.range.2 hJ (hReal i).left (hl i).1 (hl i).2.2
  have hNet : (w.margin : ℝ) ≤ (∑ i, α i * (L i * R i)) - allowance := by
    change _ ≤ (∑ i : w.Index, (fun e => e.coefficient * (μ e.left * μ e.right)) (w.termAt i)) - _
    rw [sum_terms w (fun e => e.coefficient * (μ e.left * μ e.right))]
    exact hc.margin.2
  have h := guarded_mean_lower (fun i => (w.termAt i).slot) α l r L R B hU hU hβL hβR
    hL hR hBox hPrice hNet
  refine h.trans_eq ?_
  rw [Fintype.sum_sum_type]
  have hMain (i : w.Index) :
      (w.guardedBranches J l r ρ (.inl i)).coefficient *
          (μ (w.decomposedScore (.inl i)) * μ (w.wholeTypeScore J (.inl i))) =
        α i * (match (w.termAt i).slot with
          | .left => L i * B i
          | .right => B i * R i) := by
    cases hs : (w.termAt i).slot <;>
      simp only [Witness.guardedBranches, Witness.decomposedScore, Term.scoreIn, hs, α, L, R, B] <;> ring
  have hRows := sum_congr (s₁ := (univ : Finset w.Index)) rfl (fun i _ => hMain i)
  change (∑ i, α i * (match (w.termAt i).slot with
      | .left => L i * B i | .right => B i * R i)) - C * boundaryMass U U βL βR =
    (∑ i : w.Index, (w.guardedBranches J l r ρ (.inl i)).coefficient *
      (μ (w.decomposedScore (.inl i)) * μ (w.wholeTypeScore J (.inl i)))) + _
  rw [hRows]
  simp only [Fintype.sum_bool, Witness.guardedBranches, guardSlot, Witness.decomposedScore,
    Witness.wholeTypeScore, Slot.other, Witness.gridIn, Bool.false_eq_true, if_false, if_true,
    boundaryMass, U, βL, βR, C]
  ring

/-- Once the whole profiles are identified with their boxed type means, the
guarded family supplies the model lower bound of the frozen join. -/
theorem guarded_modelLowerBound (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    (p : SRParams) (hp : srNu p = 1 / 30) {J : ℕ} (hJ : 0 < J)
    (l r : w.Index → ℝ) (ρ : w.GuardedIndex → DSWeight)
    (hl : ∀ i, ScoreBound (w.termAt i).left (l i)) (hr : ∀ i, ScoreBound (w.termAt i).right (r i))
    (hPrice : w.boundaryPrice J l r ≤ allowance)
    (hProfile : ∀ i, DS5Plan.ProfileRegular (ρ i) ∧
      DS5Plan.UniformProfile (ρ i) (commonCutoff (w.guardedBranches J l r ρ i).slot.other)
        (typeMean w.exponent (w.wholeTypeScore J i))) :
    modelLowerBound (w.guardedBranches J l r ρ) p ((w.margin : ℝ) / 8) := by
  let B := w.guardedBranches J l r ρ
  have ht : (1 / 8 : ℝ) < (w.exponent : ℝ) := by
    have h : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := Rat.cast_lt.mpr hc.range.1
    norm_num at h ⊢
    exact h
  have hm : 0 < (w.margin : ℝ) := by exact_mod_cast hc.margin.1
  have hg (s : Slot) : (w.gridIn s).Valid w.exponent := by
    cases s
    · exact hc.leftGrid
    · exact hc.rightGrid
  have hReal (i : w.GuardedIndex) : ChamberScore (w.gridIn (B i).slot) (w.decomposedScore i) := by
    cases i with
    | inl j =>
      have h := witness_terms_realizable hc (w.termAt j) (List.get_mem _ _)
      intro k u v huv
      cases hs : (w.termAt j).slot <;>
        simp only [B, Witness.guardedBranches, Witness.decomposedScore, Term.scoreIn, Witness.gridIn] at huv ⊢ <;>
        rw [hs] at huv ⊢
      · exact h.left huv
      · exact h.right huv
    | inr b => exact fun _ => rfl
  let M (i : w.GuardedIndex) : ModelInput (B i) (w.exponent : ℝ) :=
    { sharp := sharpScore (B i).slot (w.exponent : ℝ) (w.decomposedScore i)
      mean := typeMean w.exponent (w.decomposedScore i)
      boxedMean := typeMean w.exponent (w.wholeTypeScore J i)
      decomposed_eq := by cases i <;> intros <;> rfl
      subinterval := sharpScore_mean H (hg _) hc.range.1 hc.range.2 (hReal i) _
      classes := sharpScore_classEstimate (hReal i) _ ht
      regular := by cases i <;> exact (hProfile _).1
      uniform := by cases i <;> exact (hProfile _).2 }
  exact modelLowerBound_of_coefficients H B p hp ht hm M (guarded_coefficients hc hJ l r ρ hl hr hPrice)

theorem guarded_centeredGap (H : DirichletLZerosOnLine) {w : Witness} (hc : Certificate w)
    (p : SRParams) (hp : srNu p = 1 / 30) {J : ℕ} (hJ : 0 < J)
    (l r : w.Index → ℝ) (ρ : w.GuardedIndex → DSWeight)
    (hl : ∀ i, ScoreBound (w.termAt i).left (l i)) (hr : ∀ i, ScoreBound (w.termAt i).right (r i))
    (hPrice : w.boundaryPrice J l r ≤ allowance)
    (hProfile : ∀ i, DS5Plan.ProfileRegular (ρ i) ∧
      DS5Plan.UniformProfile (ρ i) (commonCutoff (w.guardedBranches J l r ρ i).slot.other)
        (typeMean w.exponent (w.wholeTypeScore J i))) :
    centeredGap (w.guardedBranches J l r ρ) p ((w.margin : ℝ) / 8) :=
  ds6_centered_gap_of _ _ _ (guarded_physicalComparison w hc hJ l r ρ hl hr)
    (guarded_modelLowerBound H hc p hp hJ l r ρ hl hr hPrice hProfile)

end

end Goldbach.DS6
