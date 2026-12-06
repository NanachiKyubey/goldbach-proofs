import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk095 : List (CompactSampleData 7) := [
  ⟨⟨![19770, 19883, 20274, 20472, 21768, 22345, 23088], 41⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk095_component0_pos : compactSamplesD7Chunk095.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk095_component0_neg : compactSamplesD7Chunk095.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk095_component0 : compactSamplesD7Chunk095.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk095_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk095_component0_neg)

theorem compactSamplesD7Chunk095_component1_pos : compactSamplesD7Chunk095.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk095_component1_neg : compactSamplesD7Chunk095.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk095_component1 : compactSamplesD7Chunk095.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk095_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk095_component1_neg)

theorem compactSamplesD7Chunk095_component2_pos : compactSamplesD7Chunk095.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk095_component2_neg : compactSamplesD7Chunk095.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk095_component2 : compactSamplesD7Chunk095.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk095_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk095_component2_neg)

theorem compactSamplesD7Chunk095_component3_pos : compactSamplesD7Chunk095.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk095_component3_neg : compactSamplesD7Chunk095.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk095_component3 : compactSamplesD7Chunk095.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk095_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk095_component3_neg)

theorem compactSamplesD7Chunk095_checked : compactSamplesD7Chunk095.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk095_component0 compactSamplesD7Chunk095_component1 compactSamplesD7Chunk095_component2 compactSamplesD7Chunk095_component3

def compactSamplesD7Chunk096 : List (CompactSampleData 7) := [
  ⟨⟨![16502, 16531, 16888, 17271, 17643, 18369, 19196], 34⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk096_component0_pos : compactSamplesD7Chunk096.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk096_component0_neg : compactSamplesD7Chunk096.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk096_component0 : compactSamplesD7Chunk096.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk096_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk096_component0_neg)

theorem compactSamplesD7Chunk096_component1_pos : compactSamplesD7Chunk096.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk096_component1_neg : compactSamplesD7Chunk096.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk096_component1 : compactSamplesD7Chunk096.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk096_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk096_component1_neg)

theorem compactSamplesD7Chunk096_component2_pos : compactSamplesD7Chunk096.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk096_component2_neg : compactSamplesD7Chunk096.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk096_component2 : compactSamplesD7Chunk096.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk096_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk096_component2_neg)

theorem compactSamplesD7Chunk096_component3_pos : compactSamplesD7Chunk096.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk096_component3_neg : compactSamplesD7Chunk096.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk096_component3 : compactSamplesD7Chunk096.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk096_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk096_component3_neg)

theorem compactSamplesD7Chunk096_checked : compactSamplesD7Chunk096.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk096_component0 compactSamplesD7Chunk096_component1 compactSamplesD7Chunk096_component2 compactSamplesD7Chunk096_component3

end Goldbach.DS6.Finite
