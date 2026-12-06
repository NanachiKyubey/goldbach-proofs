import Goldbach.DoubleSieve7GapGeometry
import Goldbach.DoubleSieve6GapGuard

/-! Realize every alternating term with its original whole score and one
table for the decomposed factor. A grid-uniform bound prices the trimming. -/

namespace Goldbach.DS7

open Finset DS6
open scoped Classical

noncomputable section

structure TermRealizable (gLeft gRight : DS6.Grid) (e : Term RoughType RoughType) : Prop where
  left : ChamberScore (geometryGrid gLeft gLeft.shortLimit) e.left
  right : ChamberScore (geometryGrid gRight gRight.shortLimit) e.right
  decomposed : ∃ D : Table, D.Valid ∧
    match e.slot with
    | .left => e.left = D.score gLeft
    | .right => e.right = D.score gRight
  whole_nonneg : match e.slot with
    | .left => ∀ u, 0 ≤ e.right u
    | .right => ∀ u, 0 ≤ e.left u

private def StateRealizable (gLeft gRight : DS6.Grid) (s : ResidualState RoughType RoughType) : Prop :=
  (∀ e ∈ s.terms, TermRealizable gLeft gRight e) ∧
    ChamberScore (geometryGrid gLeft gLeft.shortLimit) s.left ∧
    ChamberScore (geometryGrid gRight gRight.shortLimit) s.right ∧
    (∀ u, 0 ≤ s.left u) ∧ (∀ u, 0 ≤ s.right u)

private theorem prime_indicator_chamber (g : DS6.Grid) : ChamberScore g (indicator RoughType.prime) := by
  intro k u v _
  simp [indicator]

private theorem start_realizable {gLeft gRight : DS6.Grid} {t : ℚ} (hg : Grid.Valid gLeft t)
    {D : Table} (hD : D.Valid) : StateRealizable gLeft gRight
      (ResidualState.start .prime .prime (D.score gLeft)) := by
  have hScore : ChamberScore (geometryGrid gLeft gLeft.shortLimit) (D.score gLeft) := table_chamberScore hg D
  have hP : ChamberScore (geometryGrid gRight gRight.shortLimit) (indicator RoughType.prime) :=
    prime_indicator_chamber _
  have hP₀ (u : RoughType) : 0 ≤ indicator .prime u := by
    unfold indicator
    split_ifs <;> norm_num
  refine ⟨?_, ?_, hP, fun _ => le_max_left _ _, hP₀⟩
  · intro e he
    simp only [ResidualState.start, List.mem_singleton] at he
    subst e
    exact ⟨hScore, hP, ⟨D, hD, rfl⟩, hP₀⟩
  · intro k u v h
    simp [ResidualState.start, indicator, hScore h]

private theorem subtractRight_realizable {gLeft gRight : DS6.Grid} {t : ℚ} (hg : Grid.Valid gRight t)
    {D : Table} (hD : D.Valid) {s : ResidualState RoughType RoughType}
    (hs : StateRealizable gLeft gRight s) :
    StateRealizable gLeft gRight (s.subtractRight (D.score gRight)) := by
  obtain ⟨hTerms, hL, hR, hL₀, _⟩ := hs
  have hD' : ChamberScore (geometryGrid gRight gRight.shortLimit) (D.score gRight) := table_chamberScore hg D
  refine ⟨?_, hL, ?_, hL₀, fun _ => le_max_left _ _⟩
  · intro e he
    simp only [ResidualState.subtractRight, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hL, hD', ⟨D, hD, rfl⟩, hL₀⟩
    · exact hTerms _ he
  · intro k u v h
    simp [ResidualState.subtractRight, hR h, hD' h]

private theorem subtractLeft_realizable {gLeft gRight : DS6.Grid} {t : ℚ} (hg : Grid.Valid gLeft t)
    {D : Table} (hD : D.Valid) {s : ResidualState RoughType RoughType}
    (hs : StateRealizable gLeft gRight s) :
    StateRealizable gLeft gRight (s.subtractLeft (D.score gLeft)) := by
  obtain ⟨hTerms, hL, hR, _, hR₀⟩ := hs
  have hD' : ChamberScore (geometryGrid gLeft gLeft.shortLimit) (D.score gLeft) := table_chamberScore hg D
  refine ⟨?_, ?_, hR, fun _ => le_max_left _ _, hR₀⟩
  · intro e he
    simp only [ResidualState.subtractLeft, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hD', hR, ⟨D, hD, rfl⟩, hR₀⟩
    · exact hTerms _ he
  · intro k u v h
    simp [ResidualState.subtractLeft, hL h, hD' h]

private theorem state_realizable {w : Witness} (hc : Certificate w) :
    StateRealizable w.leftGrid w.rightGrid w.state := by
  have hFold (s : ResidualState RoughType RoughType) (hs : StateRealizable w.leftGrid w.rightGrid s)
      (pairs : List (Table × Table)) (hPairs : ∀ e ∈ pairs, e.1.Valid ∧ e.2.Valid) :
      StateRealizable w.leftGrid w.rightGrid (pairs.foldl (fun state pair =>
        (state.subtractRight (pair.1.score w.rightGrid)).subtractLeft (pair.2.score w.leftGrid)) s) := by
    induction pairs generalizing s with
    | nil => exact hs
    | cons pair pairs ih =>
      have hp := hPairs pair List.mem_cons_self
      exact ih _ (subtractLeft_realizable hc.leftGrid hp.2
        (subtractRight_realizable hc.rightGrid hp.1 hs)) (fun e he => hPairs _ (List.mem_cons_of_mem _ he))
  have h := hFold _ (start_realizable hc.leftGrid hc.firstScale) _ hc.pairScales
  cases hs : w.tables.lastRight with
  | none => simpa only [Witness.state, Chain.eval, hs] using h
  | some D =>
    have hD : D.Valid := hc.lastScale _ (by simp [hs])
    simpa only [Witness.state, Chain.eval, hs] using subtractRight_realizable hc.rightGrid hD h

theorem witness_terms_realizable {w : Witness} (hc : Certificate w) :
    ∀ e ∈ w.terms, TermRealizable w.leftGrid w.rightGrid e := by
  obtain ⟨hTerms, hL, hR, hL₀, hR₀⟩ := state_realizable hc
  intro e he
  cases hs : w.terminalSlot <;> simp only [Witness.terms, hs, ResidualState.corrected, List.mem_cons] at he
  · rcases he with rfl | he
    · exact ⟨fun _ => rfl, hR, ⟨roughTable, roughTable_valid, (roughTable_score _).symm⟩, hR₀⟩
    · exact hTerms _ he
  · rcases he with rfl | he
    · exact ⟨hL, fun _ => rfl, ⟨roughTable, roughTable_valid, (roughTable_score _).symm⟩, hL₀⟩
    · exact hTerms _ he


theorem table_score_bound (D : Table) (hD : D.Valid) (g : DS6.Grid) :
    ScoreBound (D.score g) (4000 * DS6.Pieces.coefficientBudget D) := by
  let C := DS6.Pieces.coefficientBudget D
  have hC : 0 ≤ C := (DS6.Pieces.coefficientBudget_pos D).le
  have hcoeff (key : Key) : |(D.coeff key : ℝ)| ≤ C := DS6.Pieces.coeff_abs_le D key
  have hscale : (1 : ℝ) ≤ D.scale := by exact_mod_cast (show 1 ≤ D.scale from hD)
  have hdiv (v : ℝ) : |v / D.scale| ≤ |v| := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg D.scale : (0 : ℝ) ≤ D.scale)]
    exact div_le_self (abs_nonneg _) hscale
  refine ⟨by positivity, (hdiv _).trans ((hcoeff _).trans (by linarith)), fun k hk u => ?_⟩
  let cell (i : Fin k) := g.primeCell (u i)
  let weight (s : Finset (Fin k)) := ∑ i ∈ s, u i
  let marked := univ.filter fun i => g.denominator * u i < (g.shortLimit : ℝ)
  let old (s : Finset (Fin k)) : ℤ :=
    if g.denominator * weight s < (g.typeILimit : ℝ) then
      D.coeff (.typeI ((s.toList.map cell).insertionSort (· ≤ ·))
        (if s.card = 1 ∨ g.aggregateKnots = [] then none else some (g.bin g.aggregateKnots (weight s))))
    else 0
  let full (i : Fin k) : ℤ := (DS6.Finite.sides i).card * D.coeff (.full (cell i))
  let split (i : Fin k) (s : Finset (Fin k)) : ℤ :=
    let a := weight s
    let b := weight (univ.erase i \ s)
    let lo := g.bin g.sideKnots (min a b)
    let hi := g.bin g.sideKnots (max a b)
    D.coeff (.split (cell i) lo none) + D.coeff (.split (cell i) lo (some hi))
  have hsets (S : Finset (Finset (Fin k))) : S.card ≤ 128 := by
    have hsub : S ⊆ (univ : Finset (Fin k)).powerset := fun s _ => mem_powerset.mpr (subset_univ s)
    have h := card_le_card hsub
    rw [card_powerset, card_univ, Fintype.card_fin] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) hk)
  have hmark : (marked.card : ℝ) ≤ 7 :=
    Nat.cast_le.mpr (marked.card_le_univ.trans (by simpa using hk))
  have hsum {α : Type} (S : Finset α) (f : α → ℝ) {A : ℝ}
      (hf : ∀ i ∈ S, |f i| ≤ A) :
      |∑ i ∈ S, f i| ≤ (S.card : ℝ) * A := by
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum hf)
  have hOld : |∑ s ∈ DS5Plan.properGroups, (old s : ℝ)| ≤ 128 * C := by
    refine (hsum _ _ (fun s _ => ?_)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsets _)) hC)
    dsimp only [old]
    by_cases h : (g.denominator : ℝ) * weight s < (g.typeILimit : ℝ)
    · rw [if_pos h]
      exact hcoeff _
    · simpa only [if_neg h, Int.cast_zero, abs_zero] using hC
  have hFull : |∑ i ∈ marked, (full i : ℝ)| ≤ 7 * (128 * C) := by
    refine (hsum _ _ (fun i _ => ?_)).trans (mul_le_mul_of_nonneg_right hmark (by positivity))
    simp only [full, Int.cast_mul, Int.cast_natCast, abs_mul]
    rw [abs_of_nonneg (Nat.cast_nonneg (DS6.Finite.sides i).card : (0 : ℝ) ≤ (DS6.Finite.sides i).card)]
    exact mul_le_mul (by exact_mod_cast hsets (DS6.Finite.sides i)) (hcoeff _) (abs_nonneg _) (by norm_num)
  have hSplit : |∑ i ∈ marked, ∑ s ∈ DS6.Finite.sides i, (split i s : ℝ)| ≤
      7 * (128 * (C + C)) := by
    refine (hsum _ _ (fun i _ => ?_)).trans (mul_le_mul_of_nonneg_right hmark (by positivity))
    refine (hsum _ _ (fun s _ => ?_)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsets _)) (by positivity))
    simp only [split, Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hcoeff _) (hcoeff _))
  change |(((((D.coeff .constant + ∑ s ∈ DS5Plan.properGroups, old s +
    ∑ i ∈ marked, full i : ℤ) : ℝ)) +
    ((∑ i ∈ marked, ∑ s ∈ DS6.Finite.sides i, split i s : ℤ) : ℝ) / 2) / D.scale)| ≤ _
  apply (hdiv _).trans
  push_cast
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hSingle := (abs_add_le (D.coeff .constant : ℝ) (∑ s ∈ DS5Plan.properGroups, (old s : ℝ))).trans
    (add_le_add (hcoeff _) hOld)
  have hT := (abs_add_le ((D.coeff .constant : ℝ) + ∑ s ∈ DS5Plan.properGroups, (old s : ℝ))
    (∑ i ∈ marked, (full i : ℝ))).trans (add_le_add hSingle hFull)
  linarith only [hT, hSplit, hC]

end

end Goldbach.DS7
