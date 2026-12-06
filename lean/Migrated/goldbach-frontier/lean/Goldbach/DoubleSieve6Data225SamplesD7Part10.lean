import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk019 : List (CompactSampleData 7) := [
  ⟨⟨![12216, 12436, 12612, 12876, 13052, 13360, 13448], 25⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

theorem compactSamplesD7Chunk019_component0_pos : compactSamplesD7Chunk019.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk019_component0_neg : compactSamplesD7Chunk019.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk019_component0 : compactSamplesD7Chunk019.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk019_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk019_component0_neg)

theorem compactSamplesD7Chunk019_component1_pos : compactSamplesD7Chunk019.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk019_component1_neg : compactSamplesD7Chunk019.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk019_component1 : compactSamplesD7Chunk019.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk019_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk019_component1_neg)

theorem compactSamplesD7Chunk019_component2_pos : compactSamplesD7Chunk019.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk019_component2_neg : compactSamplesD7Chunk019.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk019_component2 : compactSamplesD7Chunk019.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk019_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk019_component2_neg)

theorem compactSamplesD7Chunk019_component3_pos : compactSamplesD7Chunk019.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk019_component3_neg : compactSamplesD7Chunk019.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk019_component3 : compactSamplesD7Chunk019.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk019_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk019_component3_neg)

theorem compactSamplesD7Chunk019_checked : compactSamplesD7Chunk019.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk019_component0 compactSamplesD7Chunk019_component1 compactSamplesD7Chunk019_component2 compactSamplesD7Chunk019_component3

def compactSamplesD7Chunk020 : List (CompactSampleData 7) := [
  ⟨⟨![10250, 10470, 10668, 10756, 10954, 11174, 11328], 21⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

theorem compactSamplesD7Chunk020_component0_pos : compactSamplesD7Chunk020.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk020_component0_neg : compactSamplesD7Chunk020.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk020_component0 : compactSamplesD7Chunk020.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk020_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk020_component0_neg)

theorem compactSamplesD7Chunk020_component1_pos : compactSamplesD7Chunk020.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk020_component1_neg : compactSamplesD7Chunk020.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk020_component1 : compactSamplesD7Chunk020.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk020_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk020_component1_neg)

theorem compactSamplesD7Chunk020_component2_pos : compactSamplesD7Chunk020.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk020_component2_neg : compactSamplesD7Chunk020.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk020_component2 : compactSamplesD7Chunk020.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk020_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk020_component2_neg)

theorem compactSamplesD7Chunk020_component3_pos : compactSamplesD7Chunk020.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk020_component3_neg : compactSamplesD7Chunk020.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk020_component3 : compactSamplesD7Chunk020.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk020_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk020_component3_neg)

theorem compactSamplesD7Chunk020_checked : compactSamplesD7Chunk020.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk020_component0 compactSamplesD7Chunk020_component1 compactSamplesD7Chunk020_component2 compactSamplesD7Chunk020_component3

end Goldbach.DS6.Finite
