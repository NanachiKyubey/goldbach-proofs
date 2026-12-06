import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk053 : List (CompactSampleData 7) := [
  ⟨⟨![11424, 11869, 11922, 12028, 12855, 13002, 13300], 24⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk053_component0_pos : compactSamplesD7Chunk053.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk053_component0_neg : compactSamplesD7Chunk053.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk053_component0 : compactSamplesD7Chunk053.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk053_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk053_component0_neg)

theorem compactSamplesD7Chunk053_component1_pos : compactSamplesD7Chunk053.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk053_component1_neg : compactSamplesD7Chunk053.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk053_component1 : compactSamplesD7Chunk053.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk053_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk053_component1_neg)

theorem compactSamplesD7Chunk053_component2_pos : compactSamplesD7Chunk053.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk053_component2_neg : compactSamplesD7Chunk053.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk053_component2 : compactSamplesD7Chunk053.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk053_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk053_component2_neg)

theorem compactSamplesD7Chunk053_component3_pos : compactSamplesD7Chunk053.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk053_component3_neg : compactSamplesD7Chunk053.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk053_component3 : compactSamplesD7Chunk053.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk053_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk053_component3_neg)

theorem compactSamplesD7Chunk053_checked : compactSamplesD7Chunk053.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk053_component0 compactSamplesD7Chunk053_component1 compactSamplesD7Chunk053_component2 compactSamplesD7Chunk053_component3

def compactSamplesD7Chunk054 : List (CompactSampleData 7) := [
  ⟨⟨![15489, 15766, 15911, 16453, 16547, 17002, 18032], 32⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk054_component0_pos : compactSamplesD7Chunk054.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk054_component0_neg : compactSamplesD7Chunk054.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk054_component0 : compactSamplesD7Chunk054.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk054_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk054_component0_neg)

theorem compactSamplesD7Chunk054_component1_pos : compactSamplesD7Chunk054.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk054_component1_neg : compactSamplesD7Chunk054.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk054_component1 : compactSamplesD7Chunk054.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk054_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk054_component1_neg)

theorem compactSamplesD7Chunk054_component2_pos : compactSamplesD7Chunk054.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk054_component2_neg : compactSamplesD7Chunk054.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk054_component2 : compactSamplesD7Chunk054.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk054_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk054_component2_neg)

theorem compactSamplesD7Chunk054_component3_pos : compactSamplesD7Chunk054.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk054_component3_neg : compactSamplesD7Chunk054.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk054_component3 : compactSamplesD7Chunk054.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk054_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk054_component3_neg)

theorem compactSamplesD7Chunk054_checked : compactSamplesD7Chunk054.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk054_component0 compactSamplesD7Chunk054_component1 compactSamplesD7Chunk054_component2 compactSamplesD7Chunk054_component3

end Goldbach.DS6.Finite
