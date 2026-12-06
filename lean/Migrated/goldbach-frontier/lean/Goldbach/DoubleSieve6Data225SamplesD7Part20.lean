import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk039 : List (CompactSampleData 7) := [
  ⟨⟨![17694, 17738, 17936, 18420, 18684, 19432, 19696], 36⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

theorem compactSamplesD7Chunk039_component0_pos : compactSamplesD7Chunk039.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk039_component0_neg : compactSamplesD7Chunk039.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk039_component0 : compactSamplesD7Chunk039.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk039_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk039_component0_neg)

theorem compactSamplesD7Chunk039_component1_pos : compactSamplesD7Chunk039.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk039_component1_neg : compactSamplesD7Chunk039.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk039_component1 : compactSamplesD7Chunk039.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk039_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk039_component1_neg)

theorem compactSamplesD7Chunk039_component2_pos : compactSamplesD7Chunk039.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk039_component2_neg : compactSamplesD7Chunk039.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk039_component2 : compactSamplesD7Chunk039.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk039_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk039_component2_neg)

theorem compactSamplesD7Chunk039_component3_pos : compactSamplesD7Chunk039.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk039_component3_neg : compactSamplesD7Chunk039.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk039_component3 : compactSamplesD7Chunk039.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk039_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk039_component3_neg)

theorem compactSamplesD7Chunk039_checked : compactSamplesD7Chunk039.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk039_component0 compactSamplesD7Chunk039_component1 compactSamplesD7Chunk039_component2 compactSamplesD7Chunk039_component3

def compactSamplesD7Chunk040 : List (CompactSampleData 7) := [
  ⟨⟨![22068, 22121, 22535, 22817, 23294, 24227, 24938], 45⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

theorem compactSamplesD7Chunk040_component0_pos : compactSamplesD7Chunk040.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk040_component0_neg : compactSamplesD7Chunk040.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk040_component0 : compactSamplesD7Chunk040.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk040_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk040_component0_neg)

theorem compactSamplesD7Chunk040_component1_pos : compactSamplesD7Chunk040.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk040_component1_neg : compactSamplesD7Chunk040.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk040_component1 : compactSamplesD7Chunk040.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk040_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk040_component1_neg)

theorem compactSamplesD7Chunk040_component2_pos : compactSamplesD7Chunk040.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk040_component2_neg : compactSamplesD7Chunk040.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk040_component2 : compactSamplesD7Chunk040.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk040_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk040_component2_neg)

theorem compactSamplesD7Chunk040_component3_pos : compactSamplesD7Chunk040.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk040_component3_neg : compactSamplesD7Chunk040.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk040_component3 : compactSamplesD7Chunk040.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk040_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk040_component3_neg)

theorem compactSamplesD7Chunk040_checked : compactSamplesD7Chunk040.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk040_component0 compactSamplesD7Chunk040_component1 compactSamplesD7Chunk040_component2 compactSamplesD7Chunk040_component3

end Goldbach.DS6.Finite
