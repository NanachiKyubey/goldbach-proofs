import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk069 : List (CompactSampleData 7) := [
  ⟨⟨![18395, 18456, 18573, 19808, 19874, 20252, 21442], 38⟩, ⟨⟨34560000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34330000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

theorem compactSamplesD7Chunk069_component0_pos : compactSamplesD7Chunk069.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk069_component0_neg : compactSamplesD7Chunk069.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk069_component0 : compactSamplesD7Chunk069.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk069_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk069_component0_neg)

theorem compactSamplesD7Chunk069_component1_pos : compactSamplesD7Chunk069.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk069_component1_neg : compactSamplesD7Chunk069.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk069_component1 : compactSamplesD7Chunk069.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk069_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk069_component1_neg)

theorem compactSamplesD7Chunk069_component2_pos : compactSamplesD7Chunk069.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk069_component2_neg : compactSamplesD7Chunk069.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk069_component2 : compactSamplesD7Chunk069.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk069_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk069_component2_neg)

theorem compactSamplesD7Chunk069_component3_pos : compactSamplesD7Chunk069.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk069_component3_neg : compactSamplesD7Chunk069.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk069_component3 : compactSamplesD7Chunk069.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk069_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk069_component3_neg)

theorem compactSamplesD7Chunk069_checked : compactSamplesD7Chunk069.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk069_component0 compactSamplesD7Chunk069_component1 compactSamplesD7Chunk069_component2 compactSamplesD7Chunk069_component3

def compactSamplesD7Chunk070 : List (CompactSampleData 7) := [
  ⟨⟨![4481, 4509, 4537, 4579, 4593, 4621, 5080], 9⟩, ⟨⟨34560000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34330000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

theorem compactSamplesD7Chunk070_component0_pos : compactSamplesD7Chunk070.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk070_component0_neg : compactSamplesD7Chunk070.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk070_component0 : compactSamplesD7Chunk070.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk070_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk070_component0_neg)

theorem compactSamplesD7Chunk070_component1_pos : compactSamplesD7Chunk070.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk070_component1_neg : compactSamplesD7Chunk070.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk070_component1 : compactSamplesD7Chunk070.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk070_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk070_component1_neg)

theorem compactSamplesD7Chunk070_component2_pos : compactSamplesD7Chunk070.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk070_component2_neg : compactSamplesD7Chunk070.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk070_component2 : compactSamplesD7Chunk070.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk070_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk070_component2_neg)

theorem compactSamplesD7Chunk070_component3_pos : compactSamplesD7Chunk070.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk070_component3_neg : compactSamplesD7Chunk070.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk070_component3 : compactSamplesD7Chunk070.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk070_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk070_component3_neg)

theorem compactSamplesD7Chunk070_checked : compactSamplesD7Chunk070.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk070_component0 compactSamplesD7Chunk070_component1 compactSamplesD7Chunk070_component2 compactSamplesD7Chunk070_component3

end Goldbach.DS6.Finite
