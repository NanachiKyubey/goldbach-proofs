import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk047 : List (CompactSampleData 7) := [
  ⟨⟨![23272, 23689, 23914, 24220, 25094, 25775, 26836], 48⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

theorem compactSamplesD7Chunk047_component0_pos : compactSamplesD7Chunk047.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk047_component0_neg : compactSamplesD7Chunk047.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk047_component0 : compactSamplesD7Chunk047.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk047_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk047_component0_neg)

theorem compactSamplesD7Chunk047_component1_pos : compactSamplesD7Chunk047.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk047_component1_neg : compactSamplesD7Chunk047.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk047_component1 : compactSamplesD7Chunk047.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk047_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk047_component1_neg)

theorem compactSamplesD7Chunk047_component2_pos : compactSamplesD7Chunk047.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk047_component2_neg : compactSamplesD7Chunk047.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk047_component2 : compactSamplesD7Chunk047.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk047_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk047_component2_neg)

theorem compactSamplesD7Chunk047_component3_pos : compactSamplesD7Chunk047.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk047_component3_neg : compactSamplesD7Chunk047.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk047_component3 : compactSamplesD7Chunk047.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk047_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk047_component3_neg)

theorem compactSamplesD7Chunk047_checked : compactSamplesD7Chunk047.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk047_component0 compactSamplesD7Chunk047_component1 compactSamplesD7Chunk047_component2 compactSamplesD7Chunk047_component3

def compactSamplesD7Chunk048 : List (CompactSampleData 7) := [
  ⟨⟨![20744, 21152, 21368, 21762, 22621, 23147, 24006], 43⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk048_component0_pos : compactSamplesD7Chunk048.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk048_component0_neg : compactSamplesD7Chunk048.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk048_component0 : compactSamplesD7Chunk048.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk048_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk048_component0_neg)

theorem compactSamplesD7Chunk048_component1_pos : compactSamplesD7Chunk048.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk048_component1_neg : compactSamplesD7Chunk048.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk048_component1 : compactSamplesD7Chunk048.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk048_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk048_component1_neg)

theorem compactSamplesD7Chunk048_component2_pos : compactSamplesD7Chunk048.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk048_component2_neg : compactSamplesD7Chunk048.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk048_component2 : compactSamplesD7Chunk048.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk048_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk048_component2_neg)

theorem compactSamplesD7Chunk048_component3_pos : compactSamplesD7Chunk048.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk048_component3_neg : compactSamplesD7Chunk048.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk048_component3 : compactSamplesD7Chunk048.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk048_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk048_component3_neg)

theorem compactSamplesD7Chunk048_checked : compactSamplesD7Chunk048.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk048_component0 compactSamplesD7Chunk048_component1 compactSamplesD7Chunk048_component2 compactSamplesD7Chunk048_component3

end Goldbach.DS6.Finite
