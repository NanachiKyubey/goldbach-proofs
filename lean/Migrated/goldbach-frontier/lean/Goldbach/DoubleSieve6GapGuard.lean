import Goldbach.DoubleSieve6Gap
import Goldbach.DoubleSieve6ProfilesGuard
import Goldbach.DoubleSieve6ProfilesChain
import Goldbach.DoubleSieve6ProfilesCells
import Goldbach.DoubleSieve6MeanClasses

/-! Exact arithmetic comparison for the alternating chain and its two
whole-side boundary guards. -/

namespace Goldbach.DS6

open Finset Filter DS5Pieces DS5Profile
open scoped Classical

noncomputable section

def roughRamp (s : Slot) (t : ℝ) : DSWeight :=
  rampedWeight s (sharpScore s t (fun _ => 1))

theorem ramped_sharpScore_eq (s : Slot) (t : ℝ) (f : RoughType → ℝ) (X n : ℕ) :
    rampedWeight s (sharpScore s t f) X n = roughRamp s t X n * f (Pieces.arithmeticType n) := by
  simp only [rampedWeight, sharpScore, roughRamp]
  split_ifs <;> ring

private theorem roughRamp_nonneg (s : Slot) (t : ℝ) (X n : ℕ) :
    0 ≤ roughRamp s t X n := by
  unfold roughRamp rampedWeight sharpScore
  apply mul_nonneg _ (cutoff_nonneg s X n)
  split_ifs
  · exact mul_nonneg (show 0 ≤ Real.log (x X) from Real.log_natCast_nonneg X) zero_le_one
  · exact le_rfl

private theorem roughRamp_support {s : Slot} {t : ℝ} {X n : ℕ} (hn : roughRamp s t X n ≠ 0) :
    n ∈ s.support X ∧ 1 < n ∧ Squarefree n ∧ srPhi (sr2Z (Y X) t) n = 1 := by
  by_contra h
  exact hn (by simp [roughRamp, rampedWeight, sharpScore, h])

def arithmeticCell (J X n : ℕ) : FineCell J n.primeFactorsList.length :=
  fineCellOf J (fun i => Real.log (labelPrime n i : ℝ) / Real.log (x X))

def arithmeticBoxScore (g : Grid) (J : ℕ) (F : RoughType → ℝ) (X n : ℕ) : ℝ :=
  if n.Prime then F .prime else cellScore g F (arithmeticCell J X n)

def arithmeticBoundary (g : Grid) (J X n : ℕ) : Bool :=
  if n.Prime then false else decide (cellMarked g (arithmeticCell J X n))

theorem arithmeticCell_contains {g : Grid} {t : ℚ} (hG : g.Valid t) (ht : 0 < (t : ℝ))
    {J X n : ℕ} (hJ : 0 < J) (hX : 3 ≤ X) (hLog : (2 : ℝ) * J ≤ Real.log (x X))
    {s : Slot} (hn : roughRamp s (t : ℝ) X n ≠ 0) :
    relativePrimeVector n ∈ enlargedCell g (arithmeticCell J X n) := by
  obtain ⟨hSlot, hn₁, hSF, hRough⟩ := roughRamp_support hn
  obtain ⟨hlo, hhi⟩ := support_bounds s hSlot
  have hY : n ≤ Y X := hhi.trans (by unfold Y; omega)
  have hℓ : 0 < Real.log (x X) := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < X))
  have hJr : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  let u (i : PrimeLabel n) := Real.log (labelPrime n i : ℝ) / Real.log (x X)
  have hcut (i : PrimeLabel n) : (g.exponent : ℝ) ≤ relativePrimeVector n i := by
    rw [hG.exponent_eq]
    exact relativePrimeVector_cutoff ht hn₁ hY hRough i
  have hcoords : relativePrimeVector n ∈ closedTypes g n.primeFactorsList.length :=
    ⟨relativePrimeVector_monotone n hn₁, relativePrimeVector_sum hn₁ hSF, hcut⟩
  have hpl (i : PrimeLabel n) : labelPrime n i ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList (List.get_mem ..))
  have hAbs (i : PrimeLabel n) : 0 ≤ u i ∧ u i ≤ 1 := by
    refine ⟨div_nonneg (Real.log_natCast_nonneg _) hℓ.le, ?_⟩
    exact (div_le_one hℓ).mpr (Real.log_le_log (Nat.cast_pos.mpr (labelPrime_prime n i).pos)
      (Nat.cast_le.mpr ((hpl i).trans hhi)))
  apply mem_enlargedCell_of_close hJ hcoords hAbs
  intro i
  have h16 : x X / 16 ≤ (n : ℝ) := by linarith [show 0 ≤ x X from Nat.cast_nonneg X]
  have h := relative_abs_log_close hX hn₁ h16 hY (labelPrime_prime n i).one_le (hpl i)
  refine h.trans ?_
  rw [div_le_div_iff₀ hℓ hJr]
  linarith

def ScoreBound (F : RoughType → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ |F .prime| ≤ B ∧ ∀ k ≤ 7, ∀ u : Fin k → ℝ, |F (.composite k u)| ≤ B

private theorem score_value_bounds {g : Grid} {t : ℚ} (ht : 1 / 8 < (t : ℝ)) {J X n : ℕ}
    (hX : 3 ≤ X) {s : Slot} (hn : roughRamp s (t : ℝ) X n ≠ 0)
    {F : RoughType → ℝ} {B : ℝ} (hB : ScoreBound F B) :
    |F (Pieces.arithmeticType n)| ≤ B ∧ |arithmeticBoxScore g J F X n| ≤ B := by
  obtain ⟨hSlot, hn₁, _, hRough⟩ := roughRamp_support hn
  have hY := (support_bounds s hSlot).2.trans (show X ≤ Y X by unfold Y; omega)
  have hDeg := rough_length_le_seven hX (by omega : 0 < n) hY ht hRough
  by_cases hp : n.Prime
  · simpa [Pieces.arithmeticType, arithmeticBoxScore, hp] using hB.2.1
  constructor
  · rw [Pieces.arithmeticType, if_neg hp]
    exact hB.2.2 _ hDeg (relativePrimeVector n)
  · rw [arithmeticBoxScore, if_neg hp, cellScore]
    split_ifs
    · exact hB.2.2 _ hDeg _
    · simpa using hB.1

private theorem boxScore_eq_of_interior {g : Grid} {f : RoughType → ℝ} (hf : ChamberScore g f)
    {J X n : ℕ} (hCell : relativePrimeVector n ∈ enlargedCell g (arithmeticCell J X n))
    (hGuard : arithmeticBoundary g J X n = false) :
    arithmeticBoxScore g J f X n = f (Pieces.arithmeticType n) := by
  by_cases hp : n.Prime
  · simp [arithmeticBoxScore, Pieces.arithmeticType, hp]
  have hM : ¬cellMarked g (arithmeticCell J X n) := by simpa [arithmeticBoundary, hp] using hGuard
  rw [arithmeticBoxScore, if_neg hp, Pieces.arithmeticType, if_neg hp]
  exact cellScore_eq_of_unmarked hf hM hCell

abbrev Witness.Index (w : Witness) := Fin w.terms.length
abbrev Witness.GuardedIndex (w : Witness) := w.Index ⊕ Bool

def Witness.termAt (w : Witness) (i : w.Index) : Term RoughType RoughType :=
  w.terms.get i

def Witness.guardConstant (w : Witness) (leftBound rightBound : w.Index → ℝ) : ℝ :=
  boundaryConstant (fun i => (w.termAt i).coefficient) leftBound rightBound

private def guardSlot (b : Bool) : Slot := if b then .left else .right

def Witness.guardedBranches (w : Witness) (J : ℕ) (leftBound rightBound : w.Index → ℝ)
    (ρ : w.GuardedIndex → DSWeight) (i : w.GuardedIndex) : Branch :=
  match i with
  | .inl j =>
    let e := w.termAt j
    let s := e.slot
    ⟨s, e.coefficient, rampedWeight s (sharpScore s (w.exponent : ℝ) (e.scoreIn s)),
      fun X n => roughRamp s.other (w.exponent : ℝ) X n *
        arithmeticBoxScore (w.gridIn s.other) J (e.scoreIn s.other) X n, ρ i⟩
  | .inr b =>
    let s := guardSlot b
    ⟨s, -(w.guardConstant leftBound rightBound), roughRamp s (w.exponent : ℝ),
      fun X n => roughRamp s.other (w.exponent : ℝ) X n *
        (if arithmeticBoundary (w.gridIn s.other) J X n then 1 else 0), ρ i⟩

private theorem sum_terms (w : Witness) (F : Term RoughType RoughType → ℝ) :
    (∑ i : w.Index, F (w.termAt i)) = (w.terms.map F).sum := by
  rw [← List.sum_ofFn]
  have he : List.ofFn (fun i : w.Index => F (w.termAt i)) = w.terms.map F := by
    change List.ofFn (F ∘ w.terms.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [he]

/-- The exact guarded branches have the arithmetic sign at every Goldbach failure. -/
theorem guarded_physicalComparison (w : Witness) (hc : Certificate w) {J : ℕ} (hJ : 0 < J)
    (leftBound rightBound : w.Index → ℝ) (ρ : w.GuardedIndex → DSWeight)
    (hL : ∀ i, ScoreBound (w.termAt i).left (leftBound i))
    (hR : ∀ i, ScoreBound (w.termAt i).right (rightBound i)) :
    physicalComparison (w.guardedBranches J leftBound rightBound ρ) := by
  apply ds6_physical_comparison_of_pointwise
  have ht : (1 / 8 : ℝ) < (w.exponent : ℝ) := by
    have hh : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := Rat.cast_lt.mpr hc.range.1
    norm_num at hh ⊢
    exact hh
  have ht₀ : 0 < (w.exponent : ℝ) := by linarith
  let C := w.guardConstant leftBound rightBound
  let B := w.guardedBranches J leftBound rightBound ρ
  let wL := roughRamp .left (w.exponent : ℝ)
  let wR := roughRamp .right (w.exponent : ℝ)
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    ((2 : ℝ) * J)
  obtain ⟨X₀, h₀⟩ := Filter.eventually_atTop.mp hLog
  refine ⟨max 3 X₀, by omega, fun X hX n m hOff => ?_⟩
  have hX₃ : 3 ≤ X := (le_max_left ..).trans hX
  have hlog : (2 : ℝ) * J ≤ Real.log (x X) := h₀ X ((le_max_right ..).trans hX)
  let hLmark := arithmeticBoundary w.leftGrid J X n
  let hRmark := arithmeticBoundary w.rightGrid J X m
  let lv (i : w.Index) := match (w.termAt i).slot with
    | .left => (w.termAt i).left (Pieces.arithmeticType n)
    | .right => arithmeticBoxScore w.leftGrid J (w.termAt i).left X n
  let rv (i : w.Index) := match (w.termAt i).slot with
    | .left => arithmeticBoxScore w.rightGrid J (w.termAt i).right X m
    | .right => (w.termAt i).right (Pieces.arithmeticType m)
  have hEq :
      ∑ i, (B i).coefficient * (B i).physicalValue X n m =
        wL X n * wR X m *
          ((∑ i, (w.termAt i).coefficient * (lv i * rv i)) -
            C * ((if hLmark then 1 else 0) + (if hRmark then 1 else 0))) := by
    rw [Fintype.sum_sum_type]
    have hMain (i : w.Index) :
        (B (.inl i)).coefficient * (B (.inl i)).physicalValue X n m =
          wL X n * wR X m * ((w.termAt i).coefficient * (lv i * rv i)) := by
      cases hs : (w.termAt i).slot <;>
        simp only [B, Witness.guardedBranches, hs, Branch.physicalValue, Term.scoreIn, Slot.other, Witness.gridIn,
          ramped_sharpScore_eq, wL, wR, lv, rv] <;> ring
    have hGuard (i : Bool) : (B (.inr i)).coefficient * (B (.inr i)).physicalValue X n m =
        -(wL X n * wR X m) * (C * if i then (if hRmark then 1 else 0) else (if hLmark then 1 else 0)) := by
      cases i <;> simp [B, Witness.guardedBranches, guardSlot, Branch.physicalValue, Slot.other, Witness.gridIn,
        wL, wR, C, hLmark, hRmark] <;> ring
    simp_rw [hMain, hGuard, ← mul_sum]
    simp only [Fintype.sum_bool, Bool.true_eq, Bool.false_eq_true, if_true, if_false]
    ring
  change ∑ i, (B i).coefficient * (B i).physicalValue X n m ≤ 0
  rw [hEq]
  by_cases hn : wL X n = 0
  · simp [hn]
  by_cases hm : wR X m = 0
  · simp [hm]
  have hLC := arithmeticCell_contains hc.leftGrid ht₀ hJ hX₃ hlog hn
  have hRC := arithmeticCell_contains hc.rightGrid ht₀ hJ hX₃ hlog hm
  have hLeft (i : w.Index) : |lv i| ≤ leftBound i := by
    have hv := score_value_bounds (g := w.leftGrid) (J := J) ht hX₃ hn (hL i)
    cases hs : (w.termAt i).slot
    · simpa [lv, hs] using hv.1
    · simpa [lv, hs] using hv.2
  have hRight (i : w.Index) : |rv i| ≤ rightBound i := by
    have hv := score_value_bounds (g := w.rightGrid) (J := J) ht hX₃ hm (hR i)
    cases hs : (w.termAt i).slot
    · simpa [rv, hs] using hv.2
    · simpa [rv, hs] using hv.1
  apply guarded_tensor_nonpos _ leftBound rightBound lv rv hLeft hRight hLmark hRmark
    (roughRamp_nonneg ..) (roughRamp_nonneg ..)
  intro hLM hRM
  have hReal (i : w.Index) : TermRealizable w.leftGrid w.rightGrid (w.termAt i) :=
    witness_terms_realizable hc _ (List.get_mem _ _)
  have hLV (i : w.Index) : lv i = (w.termAt i).left (Pieces.arithmeticType n) := by
    cases hs : (w.termAt i).slot
    · simp [lv, hs]
    · simpa only [lv, hs] using boxScore_eq_of_interior (hReal i).left hLC hLM
  have hRV (i : w.Index) : rv i = (w.termAt i).right (Pieces.arithmeticType m) := by
    cases hs : (w.termAt i).slot
    · simpa only [rv, hs] using boxScore_eq_of_interior (hReal i).right hRC hRM
    · simp [rv, hs]
  simp_rw [hLV, hRV]
  rw [sum_terms w (fun e => e.coefficient *
    (e.left (Pieces.arithmeticType n) * e.right (Pieces.arithmeticType m)))]
  have hOpen {s : Slot} {g : Grid} {n : ℕ} (hg : g.Valid w.exponent)
      (hn : roughRamp s (w.exponent : ℝ) X n ≠ 0) : g.openType (Pieces.arithmeticType n) := by
    obtain ⟨h, hn₁, hSF, hRough⟩ := roughRamp_support hn
    exact arithmeticType_open hg ht₀ hn₁ ((support_bounds s h).2.trans (by unfold Y; omega)) hSF hRough
  exact ds6_certificate_comparison hc (hOpen hc.leftGrid hn) (hOpen hc.rightGrid hm)
    (fun h => hOff ⟨(arithmeticType_prime_iff _).mp h.1, (arithmeticType_prime_iff _).mp h.2⟩)

end

end Goldbach.DS6
