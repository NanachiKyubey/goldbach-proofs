import Goldbach.DoubleSieve6ProfilesScore

/-! Each alternating term has a decomposed table and a nonnegative whole
score on the opposite slot. -/

namespace Goldbach.DS6

open scoped Classical

noncomputable section

def roughTable : Table := ⟨1, [(.constant, 1)]⟩

theorem roughTable_valid : roughTable.Valid := by norm_num [Table.Valid, roughTable]

theorem roughTable_score (g : Grid) : roughTable.score g = fun _ => 1 := by
  funext u
  cases u <;> simp [roughTable, Table.coeff, Table.score]

def Term.scoreIn (e : Term RoughType RoughType) (s : Slot) : RoughType → ℝ :=
  match s with
  | .left => e.left
  | .right => e.right

def Witness.gridIn (w : Witness) (s : Slot) : Grid :=
  match s with
  | .left => w.leftGrid
  | .right => w.rightGrid

structure TermRealizable (gLeft gRight : Grid) (e : Term RoughType RoughType) : Prop where
  left : ChamberScore gLeft e.left
  right : ChamberScore gRight e.right
  decomposed : ∃ D : Table, D.Valid ∧
    match e.slot with
    | .left => e.left = D.score gLeft
    | .right => e.right = D.score gRight
  whole_nonneg : match e.slot with
    | .left => ∀ u, 0 ≤ e.right u
    | .right => ∀ u, 0 ≤ e.left u

private def StateRealizable (gLeft gRight : Grid) (s : ResidualState RoughType RoughType) : Prop :=
  (∀ e ∈ s.terms, TermRealizable gLeft gRight e) ∧
    ChamberScore gLeft s.left ∧ ChamberScore gRight s.right ∧
    (∀ u, 0 ≤ s.left u) ∧ (∀ u, 0 ≤ s.right u)

private theorem prime_indicator_chamber (g : Grid) : ChamberScore g (indicator RoughType.prime) := by
  intro k u v _
  simp [indicator]

private theorem start_realizable {gLeft gRight : Grid} {t : ℚ} (hg : gLeft.Valid t)
    {D : Table} (hD : D.Valid) : StateRealizable gLeft gRight
      (ResidualState.start .prime .prime (D.score gLeft)) := by
  have hScore : ChamberScore gLeft (D.score gLeft) := table_chamberScore hg D
  have hP : ChamberScore gRight (indicator RoughType.prime) := prime_indicator_chamber gRight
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

private theorem subtractRight_realizable {gLeft gRight : Grid} {t : ℚ} (hg : gRight.Valid t)
    {D : Table} (hD : D.Valid) {s : ResidualState RoughType RoughType}
    (hs : StateRealizable gLeft gRight s) :
    StateRealizable gLeft gRight (s.subtractRight (D.score gRight)) := by
  obtain ⟨hTerms, hL, hR, hL₀, _⟩ := hs
  have hD' : ChamberScore gRight (D.score gRight) := table_chamberScore hg D
  refine ⟨?_, hL, ?_, hL₀, fun _ => le_max_left _ _⟩
  · intro e he
    simp only [ResidualState.subtractRight, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hL, hD', ⟨D, hD, rfl⟩, hL₀⟩
    · exact hTerms _ he
  · intro k u v h
    simp [ResidualState.subtractRight, hR h, hD' h]

private theorem subtractLeft_realizable {gLeft gRight : Grid} {t : ℚ} (hg : gLeft.Valid t)
    {D : Table} (hD : D.Valid) {s : ResidualState RoughType RoughType}
    (hs : StateRealizable gLeft gRight s) :
    StateRealizable gLeft gRight (s.subtractLeft (D.score gLeft)) := by
  obtain ⟨hTerms, hL, hR, _, hR₀⟩ := hs
  have hD' : ChamberScore gLeft (D.score gLeft) := table_chamberScore hg D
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

end

end Goldbach.DS6
