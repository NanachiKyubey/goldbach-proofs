import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk087 : List (CompactSampleData 7) := [
  ⟨⟨![16799, 16997, 17364, 17881, 18234, 18991, 19734], 35⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk087_component0_pos : compactSamplesD7Chunk087.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk087_component0_neg : compactSamplesD7Chunk087.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk087_component0 : compactSamplesD7Chunk087.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk087_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk087_component0_neg)

theorem compactSamplesD7Chunk087_component1_pos : compactSamplesD7Chunk087.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk087_component1_neg : compactSamplesD7Chunk087.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk087_component1 : compactSamplesD7Chunk087.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk087_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk087_component1_neg)

theorem compactSamplesD7Chunk087_component2_pos : compactSamplesD7Chunk087.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk087_component2_neg : compactSamplesD7Chunk087.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk087_component2 : compactSamplesD7Chunk087.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk087_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk087_component2_neg)

theorem compactSamplesD7Chunk087_component3_pos : compactSamplesD7Chunk087.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk087_component3_neg : compactSamplesD7Chunk087.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk087_component3 : compactSamplesD7Chunk087.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk087_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk087_component3_neg)

theorem compactSamplesD7Chunk087_checked : compactSamplesD7Chunk087.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk087_component0 compactSamplesD7Chunk087_component1 compactSamplesD7Chunk087_component2 compactSamplesD7Chunk087_component3

def compactSamplesD7Chunk088 : List (CompactSampleData 7) := [
  ⟨⟨![12796, 13012, 13515, 13741, 14225, 14709, 15202], 27⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk088_component0_pos : compactSamplesD7Chunk088.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk088_component0_neg : compactSamplesD7Chunk088.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk088_component0 : compactSamplesD7Chunk088.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk088_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk088_component0_neg)

theorem compactSamplesD7Chunk088_component1_pos : compactSamplesD7Chunk088.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk088_component1_neg : compactSamplesD7Chunk088.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk088_component1 : compactSamplesD7Chunk088.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk088_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk088_component1_neg)

theorem compactSamplesD7Chunk088_component2_pos : compactSamplesD7Chunk088.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk088_component2_neg : compactSamplesD7Chunk088.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk088_component2 : compactSamplesD7Chunk088.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk088_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk088_component2_neg)

theorem compactSamplesD7Chunk088_component3_pos : compactSamplesD7Chunk088.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk088_component3_neg : compactSamplesD7Chunk088.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk088_component3 : compactSamplesD7Chunk088.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk088_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk088_component3_neg)

theorem compactSamplesD7Chunk088_checked : compactSamplesD7Chunk088.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk088_component0 compactSamplesD7Chunk088_component1 compactSamplesD7Chunk088_component2 compactSamplesD7Chunk088_component3

end Goldbach.DS6.Finite
