import Goldbach.DoubleSieve6Data225SamplePoint

/-! The four split projections are small literal lists, checked against the tables. -/

namespace Goldbach.DS6.Finite

private def compactSplitD1 : NatTable :=
  ⟨compactD1.scale, [(.split 0 0 none, ⟨80000000, 0⟩), (.split 0 1 none, ⟨75000000, 0⟩)]⟩

private def compactSplitD2 : NatTable :=
  ⟨compactD2.scale, [(.split 0 0 none, ⟨80000000, 0⟩), (.split 0 1 none, ⟨80000000, 0⟩)]⟩

private def compactSplitD3 : NatTable :=
  ⟨compactD3.scale, [(.split 0 0 none, ⟨0, 75000000⟩), (.split 0 1 none, ⟨0, 80000000⟩)]⟩

private def compactSplitD4 : NatTable :=
  ⟨compactD4.scale, [(.split 0 0 none, ⟨80000000, 0⟩), (.split 0 1 none, ⟨80000000, 0⟩)]⟩

private theorem compactSplitD1_eq : compactSplitD1 = compactD1.splitProjection := rfl
private theorem compactSplitD2_eq : compactSplitD2 = compactD2.splitProjection := rfl
private theorem compactSplitD3_eq : compactSplitD3 = compactD3.splitProjection := rfl
private theorem compactSplitD4_eq : compactSplitD4 = compactD4.splitProjection := rfl

def CompactSampleData.checkSplitLane {k : ℕ} (s : CompactSampleData k) (i : Fin 4) (positive : Bool) : Bool :=
  let (table, splits, want) := match i.val with
    | 0 => (compactD1, compactSplitD1, s.scores.first)
    | 1 => (compactD2, compactSplitD2, s.scores.second)
    | 2 => (compactD3, compactSplitD3, s.scores.third)
    | _ => (compactD4, compactSplitD4, s.scores.fourth)
  let actual := evalPointWithSplitTable compactGrid table splits s.point
  if positive then want.pos == actual.pos else want.neg == actual.neg

theorem CompactSampleData.checkSplitLane_eq {k : ℕ} (s : CompactSampleData k) (i : Fin 4) (positive : Bool) :
    s.checkSplitLane i positive = s.checkComponentLane i positive := by
  fin_cases i <;>
    simp only [checkSplitLane, checkComponentLane, compactSplitD1_eq, compactSplitD2_eq, compactSplitD3_eq,
      compactSplitD4_eq, evalPointWithSplitTable_eq]

theorem compactLaneCheck_of_split {k : ℕ} {rows : List (CompactSampleData k)} {i : Fin 4} {positive : Bool}
    (h : rows.all (·.checkSplitLane i positive) = true) : rows.all (·.checkComponentLane i positive) = true := by
  exact List.all_eq_true.mpr fun s hs => (s.checkSplitLane_eq i positive) ▸ List.all_eq_true.mp h s hs

end Goldbach.DS6.Finite
