import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk097 : List (CompactSampleData 7) := [
  ⟨⟨![18330, 18387, 18777, 19432, 19865, 20563, 21446], 38⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk097_component0_pos : compactSamplesD7Chunk097.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk097_component0_neg : compactSamplesD7Chunk097.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk097_component0 : compactSamplesD7Chunk097.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk097_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk097_component0_neg)

theorem compactSamplesD7Chunk097_component1_pos : compactSamplesD7Chunk097.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk097_component1_neg : compactSamplesD7Chunk097.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk097_component1 : compactSamplesD7Chunk097.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk097_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk097_component1_neg)

theorem compactSamplesD7Chunk097_component2_pos : compactSamplesD7Chunk097.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk097_component2_neg : compactSamplesD7Chunk097.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk097_component2 : compactSamplesD7Chunk097.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk097_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk097_component2_neg)

theorem compactSamplesD7Chunk097_component3_pos : compactSamplesD7Chunk097.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk097_component3_neg : compactSamplesD7Chunk097.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk097_component3 : compactSamplesD7Chunk097.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk097_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk097_component3_neg)

theorem compactSamplesD7Chunk097_checked : compactSamplesD7Chunk097.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk097_component0 compactSamplesD7Chunk097_component1 compactSamplesD7Chunk097_component2 compactSamplesD7Chunk097_component3

def compactSamplesD7Chunk098 : List (CompactSampleData 7) := [
  ⟨⟨![12861, 12936, 13485, 13729, 14306, 14667, 15216], 27⟩, ⟨⟨34470000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34410000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk098_component0_pos : compactSamplesD7Chunk098.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk098_component0_neg : compactSamplesD7Chunk098.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk098_component0 : compactSamplesD7Chunk098.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk098_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk098_component0_neg)

theorem compactSamplesD7Chunk098_component1_pos : compactSamplesD7Chunk098.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk098_component1_neg : compactSamplesD7Chunk098.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk098_component1 : compactSamplesD7Chunk098.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk098_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk098_component1_neg)

theorem compactSamplesD7Chunk098_component2_pos : compactSamplesD7Chunk098.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk098_component2_neg : compactSamplesD7Chunk098.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk098_component2 : compactSamplesD7Chunk098.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk098_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk098_component2_neg)

theorem compactSamplesD7Chunk098_component3_pos : compactSamplesD7Chunk098.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk098_component3_neg : compactSamplesD7Chunk098.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk098_component3 : compactSamplesD7Chunk098.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk098_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk098_component3_neg)

theorem compactSamplesD7Chunk098_checked : compactSamplesD7Chunk098.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk098_component0 compactSamplesD7Chunk098_component1 compactSamplesD7Chunk098_component2 compactSamplesD7Chunk098_component3

end Goldbach.DS6.Finite
