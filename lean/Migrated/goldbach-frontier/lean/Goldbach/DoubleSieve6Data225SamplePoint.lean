import Goldbach.DoubleSieve6Data225SampleChecks

/-! Reduce sample coordinates and group sums directly in higher-degree shards. -/

namespace Goldbach.DS6.Finite

def CompactSampleData.pointCheck {k : ℕ} (s : CompactSampleData k) : Bool :=
  s.scores.check ⟨evalPoint compactGrid compactD1 s.point, evalPoint compactGrid compactD2 s.point,
    evalPoint compactGrid compactD3 s.point, evalPoint compactGrid compactD4 s.point⟩

theorem CompactSampleData.pointCheck_eq {k : ℕ} (s : CompactSampleData k) : s.pointCheck = s.check := by
  simp only [pointCheck, check, CompactSampleScores.evaluate, evalPoint_eq, evalLists_eq]

theorem compactSampleChecks_of_points {k : ℕ} {rows : List (CompactSampleData k)}
    (h : rows.all CompactSampleData.pointCheck = true) : rows.all CompactSampleData.check = true := by
  apply List.all_eq_true.mpr
  intro s hs
  rw [← CompactSampleData.pointCheck_eq]
  exact List.all_eq_true.mp h s hs

/-- Check one natural-number lane of one table. -/
def CompactSampleData.checkComponentLane {k : ℕ} (s : CompactSampleData k) (i : Fin 4) (positive : Bool) : Bool :=
  let (table, want) := match i.val with
    | 0 => (compactD1, s.scores.first)
    | 1 => (compactD2, s.scores.second)
    | 2 => (compactD3, s.scores.third)
    | _ => (compactD4, s.scores.fourth)
  let actual := evalPoint compactGrid table s.point
  if positive then want.pos == actual.pos else want.neg == actual.neg

def CompactSampleData.checkComponent {k : ℕ} (s : CompactSampleData k) (i : Fin 4) : Bool :=
  s.checkComponentLane i true && s.checkComponentLane i false

theorem compactComponentChecks_of_lanes {k : ℕ} {rows : List (CompactSampleData k)} {i : Fin 4}
    (hp : rows.all (·.checkComponentLane i true) = true) (hn : rows.all (·.checkComponentLane i false) = true) :
    rows.all (·.checkComponent i) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp hp s hs, List.all_eq_true.mp hn s hs⟩

theorem compactSampleChecks_of_components {k : ℕ} {rows : List (CompactSampleData k)}
    (h₀ : rows.all (·.checkComponent 0) = true) (h₁ : rows.all (·.checkComponent 1) = true)
    (h₂ : rows.all (·.checkComponent 2) = true) (h₃ : rows.all (·.checkComponent 3) = true) :
    rows.all CompactSampleData.check = true := by
  apply List.all_eq_true.mpr
  intro s hs
  rw [← CompactSampleData.pointCheck_eq]
  change (s.checkComponent 0 && s.checkComponent 1 && s.checkComponent 2 && s.checkComponent 3) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨List.all_eq_true.mp h₀ s hs, List.all_eq_true.mp h₁ s hs⟩, List.all_eq_true.mp h₂ s hs⟩,
    List.all_eq_true.mp h₃ s hs⟩

end Goldbach.DS6.Finite
