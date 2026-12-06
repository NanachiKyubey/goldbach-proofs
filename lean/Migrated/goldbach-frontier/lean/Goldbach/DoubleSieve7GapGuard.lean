import Goldbach.DoubleSieve7GapTrim
import Goldbach.DoubleSieve7GapTerms
import Goldbach.DoubleSieve6VarianceAssembly
import Batteries.Tactic.OpenPrivate

/-! The physical branches share the original whole labels, the trimmed
decomposed tables, and the two boundary corrections. -/

namespace Goldbach.DS7

open Finset DS6
open scoped Classical

noncomputable section

open private guardSlot sum_terms roughRamp_support roughRamp_nonneg
  score_value_bounds boxScore_eq_of_interior from Goldbach.DoubleSieve6GapGuard

theorem Certificate.grid_valid {w : Witness} (hc : Certificate w) (s : Slot) :
    Grid.Valid (w.gridIn s) w.exponent := by
  cases s
  · exact hc.leftGrid
  · exact hc.rightGrid

theorem Certificate.eighth_lt {w : Witness} (hc : Certificate w) :
    (1 / 8 : ℝ) < (w.exponent : ℝ) := by
  have h : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := Rat.cast_lt.mpr hc.range.1
  simpa using h

theorem Certificate.le_sixth {w : Witness} (hc : Certificate w) : w.exponent ≤ 1 / 6 :=
  hc.range.2.le.trans (by norm_num)

private theorem term_table_exists {w : Witness} (hc : Certificate w) (i : w.Index) :
    ∃ D : Table, D.Valid ∧ (w.termAt i).scoreIn (w.termAt i).slot =
      D.score (w.gridIn (w.termAt i).slot) := by
  obtain ⟨D, hD, h⟩ :=
    (witness_terms_realizable hc (w.termAt i) (List.get_mem w.terms i)).decomposed
  refine ⟨D, hD, ?_⟩
  cases hs : (w.termAt i).slot <;> simpa only [hs, Term.scoreIn, Witness.gridIn] using h

def termTable {w : Witness} (hc : Certificate w) (i : w.Index) : Table :=
  (term_table_exists hc i).choose

theorem termTable_spec {w : Witness} (hc : Certificate w) (i : w.Index) :
    (termTable hc i).Valid ∧ (w.termAt i).scoreIn (w.termAt i).slot =
      (termTable hc i).score (w.gridIn (w.termAt i).slot) :=
  (term_table_exists hc i).choose_spec

def branchSlot (w : Witness) (i : w.GuardedIndex) : Slot :=
  match i with
  | .inl j => (w.termAt j).slot
  | .inr b => guardSlot b

def branchTable {w : Witness} (hc : Certificate w) (i : w.GuardedIndex) : Table :=
  match i with
  | .inl j => termTable hc j
  | .inr _ => roughTable

theorem branchTable_valid {w : Witness} (hc : Certificate w) (i : w.GuardedIndex) :
    (branchTable hc i).Valid := by
  cases i
  · exact (termTable_spec hc _).1
  · exact roughTable_valid

def decomposedScore {w : Witness} (hc : Certificate w) (N : ℕ) (i : w.GuardedIndex) :
    RoughType → ℝ :=
  (branchTable hc i).score (trimGrid N (w.gridIn (branchSlot w i)))

private theorem whole_nonneg {w : Witness} (hc : Certificate w) (j : w.Index) :
    ∀ u, 0 ≤ (w.termAt j).scoreIn (w.termAt j).slot.other u := by
  have h := (witness_terms_realizable hc (w.termAt j) (List.get_mem _ _)).whole_nonneg
  cases hs : (w.termAt j).slot <;> simpa only [hs, Term.scoreIn, Slot.other] using h

def boxLabels {w : Witness} (hc : Certificate w) (J : ℕ) (i : w.GuardedIndex) : BoxLabels J :=
  let g := guardGrid (w.gridIn (branchSlot w i).other)
  match i with
  | .inl j => BoxLabels.boxed g ((w.termAt j).scoreIn (w.termAt j).slot.other) (whole_nonneg hc j)
  | .inr _ => BoxLabels.boundary J g

def guardedBranches {w : Witness} (hc : Certificate w) (J N : ℕ) (l r : w.Index → ℝ)
    (ρ : w.GuardedIndex → DSWeight) (i : w.GuardedIndex) : Branch :=
  let s := branchSlot w i
  let coefficient := match i with
    | .inl j => (w.termAt j).coefficient
    | .inr _ => -(w.guardConstant l r)
  ⟨s, coefficient, rampedWeight s (sharpScore s w.exponent (decomposedScore hc N i)),
    (boxLabels hc J i).weight s.other w.exponent, ρ i⟩

theorem choose_scoreBounds {w : Witness} (hc : Certificate w) :
    ∃ l r : w.Index → ℝ, (∀ i, ScoreBound (w.termAt i).left (l i)) ∧
      (∀ i, ScoreBound (w.termAt i).right (r i)) ∧
      ∀ N i, ScoreBound (decomposedScore hc N (.inl i))
        (match (w.termAt i).slot with | .left => l i | .right => r i) := by
  have hReal (i : w.Index) := witness_terms_realizable hc (w.termAt i) (List.get_mem w.terms i)
  have hL (i : w.Index) : ∃ B, ScoreBound (w.termAt i).left B :=
    ChamberScore.bounded (g := guardGrid w.leftGrid) (hReal i).left
  have hR (i : w.Index) : ∃ B, ScoreBound (w.termAt i).right B :=
    ChamberScore.bounded (g := guardGrid w.rightGrid) (hReal i).right
  choose l hl using hL
  choose r hr using hR
  let c (i : w.Index) := 4000 * DS6.Pieces.coefficientBudget (termTable hc i)
  have hC (i : w.Index) : 0 ≤ c i :=
    mul_nonneg (by norm_num) (DS6.Pieces.coefficientBudget_pos _).le
  have extend {f : RoughType → ℝ} {A B : ℝ} (hf : ScoreBound f A) (hAB : A ≤ B) :
      ScoreBound f B :=
    ⟨hf.1.trans hAB, hf.2.1.trans hAB, fun k hk u => (hf.2.2 k hk u).trans hAB⟩
  refine ⟨fun i => l i + c i, fun i => r i + c i,
    fun i => extend (hl i) (le_add_of_nonneg_right (hC i)),
    fun i => extend (hr i) (le_add_of_nonneg_right (hC i)), fun N i => ?_⟩
  have hD : ScoreBound (decomposedScore hc N (.inl i)) (c i) :=
    table_score_bound (termTable hc i) (termTable_spec hc i).1 _
  cases hs : (w.termAt i).slot
  · exact extend hD (le_add_of_nonneg_left (hl i).1)
  · exact extend hD (le_add_of_nonneg_left (hr i).1)

private theorem boundary_arithmeticScore (g : DS6.Grid) (J X n : ℕ) :
    (BoxLabels.boundary J g).arithmeticScore X n =
      if arithmeticBoundary g J X n then 1 else 0 := by
  by_cases hp : n.Prime
  · simp [arithmeticBoundary, BoxLabels.arithmeticScore, BoxLabels.boundary, hp]
  · by_cases hM : cellMarked g (arithmeticCell J X n) <;>
      simp [arithmeticBoundary, BoxLabels.arithmeticScore, BoxLabels.boundary, hp, hM]

private theorem trimmedArithmetic_eq {g : DS6.Grid} (hg : 0 < g.denominator)
    {J N X n : ℕ} {t : ℚ} (ht : 1 / 8 < (t : ℝ)) (hN : 0 < N)
    (hCover : TrimCovered g J N) (hX : 3 ≤ X) {s : Slot}
    (hn : roughRamp s t X n ≠ 0)
    (hCell : DS5Profile.relativePrimeVector n ∈ enlargedCell (guardGrid g) (arithmeticCell J X n))
    (hMark : arithmeticBoundary (guardGrid g) J X n = false) (D : Table) :
    D.score (trimGrid N g) (DS6.Pieces.arithmeticType n) =
      D.score g (DS6.Pieces.arithmeticType n) := by
  by_cases hp : n.Prime
  · simp only [DS6.Pieces.arithmeticType, if_pos hp, Table.score]
  have hM : ¬cellMarked (guardGrid g) (arithmeticCell J X n) := by
    simpa [arithmeticBoundary, hp] using hMark
  obtain ⟨hSlot, hn₁, _, hRough⟩ := roughRamp_support hn
  have hY := (support_bounds s hSlot).2.trans (show X ≤ Y X by unfold Y; omega)
  have hk := DS5Pieces.rough_length_le_seven hX (by omega : 0 < n) hY ht hRough
  rw [DS6.Pieces.arithmeticType, if_neg hp]
  exact trimScore_eq_of_unmarked hg hN hCover hk D hCell hM

theorem guarded_physicalComparison {w : Witness} (hc : Certificate w) {J N : ℕ}
    (hJ : 0 < J) (hN : 0 < N) (hCover : ∀ s, TrimCovered (w.gridIn s) J N)
    (l r : w.Index → ℝ) (ρ : w.GuardedIndex → DSWeight)
    (hL : ∀ i, ScoreBound (w.termAt i).left (l i))
    (hR : ∀ i, ScoreBound (w.termAt i).right (r i))
    (hD : ∀ i, ScoreBound (decomposedScore hc N (.inl i))
      (match (w.termAt i).slot with | .left => l i | .right => r i)) :
    physicalComparison (guardedBranches hc J N l r ρ) := by
  apply ds6_physical_comparison_of_pointwise
  have ht := hc.eighth_lt
  have ht₀ : 0 < (w.exponent : ℝ) := by linarith
  have hV (s : Slot) : (guardGrid (w.gridIn s)).Valid w.exponent :=
    guardGrid_valid (hc.grid_valid s) hc.le_sixth
  let C := w.guardConstant l r
  let B := guardedBranches hc J N l r ρ
  let wL := roughRamp .left (w.exponent : ℝ)
  let wR := roughRamp .right (w.exponent : ℝ)
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    ((2 : ℝ) * J)
  obtain ⟨X₀, h₀⟩ := Filter.eventually_atTop.mp hLog
  refine ⟨max 3 X₀, by omega, fun X hX n m hOff => ?_⟩
  have hX₃ : 3 ≤ X := (le_max_left ..).trans hX
  have hlog : (2 : ℝ) * J ≤ Real.log (x X) := h₀ X ((le_max_right ..).trans hX)
  let gL := guardGrid w.leftGrid
  let gR := guardGrid w.rightGrid
  let LM := arithmeticBoundary gL J X n
  let RM := arithmeticBoundary gR J X m
  let lv (i : w.Index) := match (w.termAt i).slot with
    | .left => decomposedScore hc N (.inl i) (DS6.Pieces.arithmeticType n)
    | .right => arithmeticBoxScore gL J (w.termAt i).left X n
  let rv (i : w.Index) := match (w.termAt i).slot with
    | .left => arithmeticBoxScore gR J (w.termAt i).right X m
    | .right => decomposedScore hc N (.inl i) (DS6.Pieces.arithmeticType m)
  have hEq :
      ∑ i, (B i).coefficient * (B i).physicalValue X n m =
        wL X n * wR X m *
          ((∑ i, (w.termAt i).coefficient * (lv i * rv i)) -
            C * ((if LM then 1 else 0) + (if RM then 1 else 0))) := by
    rw [Fintype.sum_sum_type]
    have hMain (i : w.Index) :
        (B (.inl i)).coefficient * (B (.inl i)).physicalValue X n m =
          wL X n * wR X m * ((w.termAt i).coefficient * (lv i * rv i)) := by
      cases hs : (w.termAt i).slot <;>
        simp only [B, guardedBranches, branchSlot, hs, Branch.physicalValue, Term.scoreIn, Slot.other,
          Witness.gridIn, ramped_sharpScore_eq, wL, wR, lv, rv, gL, gR, boxLabels, BoxLabels.weight,
          BoxLabels.arithmeticScore, BoxLabels.boxed, arithmeticBoxScore] <;> ring_nf
    have hGuard (i : Bool) : (B (.inr i)).coefficient * (B (.inr i)).physicalValue X n m =
        -(wL X n * wR X m) * (C * if i then (if RM then 1 else 0) else (if LM then 1 else 0)) := by
      cases i <;> simp [B, guardedBranches, branchSlot, guardSlot, Branch.physicalValue, Slot.other,
        Witness.gridIn, boxLabels, BoxLabels.weight, boundary_arithmeticScore, decomposedScore,
        branchTable, roughTable_score, roughRamp, wL, wR, C, LM, RM, gL, gR] <;> ring_nf
    simp_rw [hMain, hGuard, ← mul_sum]
    simp only [Fintype.sum_bool, Bool.false_eq_true, if_true, if_false]
    ring
  change ∑ i, (B i).coefficient * (B i).physicalValue X n m ≤ 0
  rw [hEq]
  by_cases hn : wL X n = 0
  · simp [hn]
  by_cases hm : wR X m = 0
  · simp [hm]
  have hLC := arithmeticCell_contains (hV .left) ht₀ hJ hX₃ hlog hn
  have hRC := arithmeticCell_contains (hV .right) ht₀ hJ hX₃ hlog hm
  have hLeft (i : w.Index) : |lv i| ≤ l i := by
    have hd := hD i
    cases hs : (w.termAt i).slot
    · simpa only [lv, hs] using
        (score_value_bounds (g := gL) (J := J) ht hX₃ hn (by simpa only [hs] using hd)).1
    · simpa only [lv, hs] using (score_value_bounds (g := gL) (J := J) ht hX₃ hn (hL i)).2
  have hRight (i : w.Index) : |rv i| ≤ r i := by
    have hd := hD i
    cases hs : (w.termAt i).slot
    · simpa only [rv, hs] using (score_value_bounds (g := gR) (J := J) ht hX₃ hm (hR i)).2
    · simpa only [rv, hs] using
        (score_value_bounds (g := gR) (J := J) ht hX₃ hm (by simpa only [hs] using hd)).1
  apply guarded_tensor_nonpos _ l r lv rv hLeft hRight LM RM
    (roughRamp_nonneg ..) (roughRamp_nonneg ..)
  intro hLM hRM
  have hReal (i : w.Index) : TermRealizable w.leftGrid w.rightGrid (w.termAt i) :=
    witness_terms_realizable hc _ (List.get_mem _ _)
  have hLV (i : w.Index) : lv i = (w.termAt i).left (DS6.Pieces.arithmeticType n) := by
    cases hs : (w.termAt i).slot
    · have he := trimmedArithmetic_eq hc.leftGrid.denominator_pos ht hN (hCover .left) hX₃
        hn hLC hLM (termTable hc i)
      have hD' : (w.termAt i).left = (termTable hc i).score w.leftGrid := by
        simpa only [hs, Term.scoreIn, Witness.gridIn] using (termTable_spec hc i).2
      simpa only [lv, decomposedScore, branchSlot, branchTable, hs, Witness.gridIn, hD'] using he
    · simpa only [lv, hs] using boxScore_eq_of_interior (g := gL) (hReal i).left hLC hLM
  have hRV (i : w.Index) : rv i = (w.termAt i).right (DS6.Pieces.arithmeticType m) := by
    cases hs : (w.termAt i).slot
    · simpa only [rv, hs] using boxScore_eq_of_interior (g := gR) (hReal i).right hRC hRM
    · have he := trimmedArithmetic_eq hc.rightGrid.denominator_pos ht hN (hCover .right) hX₃
        hm hRC hRM (termTable hc i)
      have hD' : (w.termAt i).right = (termTable hc i).score w.rightGrid := by
        simpa only [hs, Term.scoreIn, Witness.gridIn] using (termTable_spec hc i).2
      simpa only [rv, decomposedScore, branchSlot, branchTable, hs, Witness.gridIn, hD'] using he
  simp_rw [hLV, hRV]
  rw [sum_terms w (fun e => e.coefficient *
    (e.left (DS6.Pieces.arithmeticType n) * e.right (DS6.Pieces.arithmeticType m)))]
  have hOpen (s : Slot) {a : ℕ} (ha : roughRamp s (w.exponent : ℝ) X a ≠ 0) :
      (w.gridIn s).openType (DS6.Pieces.arithmeticType a) := by
    obtain ⟨h, ha₁, hSF, hRough⟩ := roughRamp_support ha
    exact geometryGrid_openType (hc.grid_valid s)
      (arithmeticType_open (hV s) ht₀ ha₁ ((support_bounds s h).2.trans (by unfold Y; omega)) hSF hRough)
  exact ds6_alternating_comparison w.tables RoughType.prime RoughType.prime (Table.score w.leftGrid)
    (Table.score w.rightGrid) w.terminalSlot w.peak (leftTypes := w.leftGrid.openType)
    (rightTypes := w.rightGrid.openType) hc.terminal (hOpen .left hn) (hOpen .right hm)
    (fun h => hOff ⟨(arithmeticType_prime_iff _).mp h.1, (arithmeticType_prime_iff _).mp h.2⟩)

end

end Goldbach.DS7
