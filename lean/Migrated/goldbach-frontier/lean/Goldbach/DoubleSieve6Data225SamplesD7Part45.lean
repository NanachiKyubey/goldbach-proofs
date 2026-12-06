import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk089 : List (CompactSampleData 7) := [
  ⟨⟨![10840, 11238, 11328, 11508, 12242, 12752, 12892], 23⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk089_component0_pos : compactSamplesD7Chunk089.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk089_component0_neg : compactSamplesD7Chunk089.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk089_component0 : compactSamplesD7Chunk089.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk089_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk089_component0_neg)

theorem compactSamplesD7Chunk089_component1_pos : compactSamplesD7Chunk089.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk089_component1_neg : compactSamplesD7Chunk089.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk089_component1 : compactSamplesD7Chunk089.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk089_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk089_component1_neg)

theorem compactSamplesD7Chunk089_component2_pos : compactSamplesD7Chunk089.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk089_component2_neg : compactSamplesD7Chunk089.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk089_component2 : compactSamplesD7Chunk089.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk089_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk089_component2_neg)

theorem compactSamplesD7Chunk089_component3_pos : compactSamplesD7Chunk089.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk089_component3_neg : compactSamplesD7Chunk089.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk089_component3 : compactSamplesD7Chunk089.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk089_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk089_component3_neg)

theorem compactSamplesD7Chunk089_checked : compactSamplesD7Chunk089.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk089_component0 compactSamplesD7Chunk089_component1 compactSamplesD7Chunk089_component2 compactSamplesD7Chunk089_component3

def compactSamplesD7Chunk090 : List (CompactSampleData 7) := [
  ⟨⟨![10137, 10339, 10372, 10746, 10784, 11360, 11862], 21⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk090_component0_pos : compactSamplesD7Chunk090.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk090_component0_neg : compactSamplesD7Chunk090.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk090_component0 : compactSamplesD7Chunk090.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk090_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk090_component0_neg)

theorem compactSamplesD7Chunk090_component1_pos : compactSamplesD7Chunk090.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk090_component1_neg : compactSamplesD7Chunk090.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk090_component1 : compactSamplesD7Chunk090.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk090_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk090_component1_neg)

theorem compactSamplesD7Chunk090_component2_pos : compactSamplesD7Chunk090.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk090_component2_neg : compactSamplesD7Chunk090.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk090_component2 : compactSamplesD7Chunk090.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk090_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk090_component2_neg)

theorem compactSamplesD7Chunk090_component3_pos : compactSamplesD7Chunk090.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk090_component3_neg : compactSamplesD7Chunk090.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk090_component3 : compactSamplesD7Chunk090.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk090_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk090_component3_neg)

theorem compactSamplesD7Chunk090_checked : compactSamplesD7Chunk090.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk090_component0 compactSamplesD7Chunk090_component1 compactSamplesD7Chunk090_component2 compactSamplesD7Chunk090_component3

end Goldbach.DS6.Finite
