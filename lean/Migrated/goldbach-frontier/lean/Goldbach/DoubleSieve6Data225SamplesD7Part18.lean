import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk035 : List (CompactSampleData 7) := [
  ⟨⟨![13642, 14302, 14572, 15091, 15240, 15339, 16214], 29⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk035_component0_pos : compactSamplesD7Chunk035.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk035_component0_neg : compactSamplesD7Chunk035.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk035_component0 : compactSamplesD7Chunk035.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk035_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk035_component0_neg)

theorem compactSamplesD7Chunk035_component1_pos : compactSamplesD7Chunk035.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk035_component1_neg : compactSamplesD7Chunk035.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk035_component1 : compactSamplesD7Chunk035.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk035_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk035_component1_neg)

theorem compactSamplesD7Chunk035_component2_pos : compactSamplesD7Chunk035.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk035_component2_neg : compactSamplesD7Chunk035.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk035_component2 : compactSamplesD7Chunk035.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk035_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk035_component2_neg)

theorem compactSamplesD7Chunk035_component3_pos : compactSamplesD7Chunk035.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk035_component3_neg : compactSamplesD7Chunk035.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk035_component3 : compactSamplesD7Chunk035.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk035_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk035_component3_neg)

theorem compactSamplesD7Chunk035_checked : compactSamplesD7Chunk035.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk035_component0 compactSamplesD7Chunk035_component1 compactSamplesD7Chunk035_component2 compactSamplesD7Chunk035_component3

def compactSamplesD7Chunk036 : List (CompactSampleData 7) := [
  ⟨⟨![10337, 11035, 11221, 11314, 11435, 11564, 12294], 22⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk036_component0_pos : compactSamplesD7Chunk036.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk036_component0_neg : compactSamplesD7Chunk036.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk036_component0 : compactSamplesD7Chunk036.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk036_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk036_component0_neg)

theorem compactSamplesD7Chunk036_component1_pos : compactSamplesD7Chunk036.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk036_component1_neg : compactSamplesD7Chunk036.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk036_component1 : compactSamplesD7Chunk036.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk036_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk036_component1_neg)

theorem compactSamplesD7Chunk036_component2_pos : compactSamplesD7Chunk036.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk036_component2_neg : compactSamplesD7Chunk036.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk036_component2 : compactSamplesD7Chunk036.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk036_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk036_component2_neg)

theorem compactSamplesD7Chunk036_component3_pos : compactSamplesD7Chunk036.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk036_component3_neg : compactSamplesD7Chunk036.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk036_component3 : compactSamplesD7Chunk036.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk036_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk036_component3_neg)

theorem compactSamplesD7Chunk036_checked : compactSamplesD7Chunk036.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk036_component0 compactSamplesD7Chunk036_component1 compactSamplesD7Chunk036_component2 compactSamplesD7Chunk036_component3

end Goldbach.DS6.Finite
