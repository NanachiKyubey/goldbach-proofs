import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk199 : List (CompactSampleData 7) := [
  ⟨⟨![22951, 23095, 23341, 24746, 24866, 25988, 27813], 48⟩, ⟨⟨29710000000, 29640000000⟩, ⟨30844444432, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28863770014⟩⟩⟩]

theorem compactSamplesD7Chunk199_component0_pos : compactSamplesD7Chunk199.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk199_component0_neg : compactSamplesD7Chunk199.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk199_component0 : compactSamplesD7Chunk199.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk199_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk199_component0_neg)

theorem compactSamplesD7Chunk199_component1_pos : compactSamplesD7Chunk199.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk199_component1_neg : compactSamplesD7Chunk199.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk199_component1 : compactSamplesD7Chunk199.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk199_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk199_component1_neg)

theorem compactSamplesD7Chunk199_component2_pos : compactSamplesD7Chunk199.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk199_component2_neg : compactSamplesD7Chunk199.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk199_component2 : compactSamplesD7Chunk199.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk199_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk199_component2_neg)

theorem compactSamplesD7Chunk199_component3_pos : compactSamplesD7Chunk199.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk199_component3_neg : compactSamplesD7Chunk199.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk199_component3 : compactSamplesD7Chunk199.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk199_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk199_component3_neg)

theorem compactSamplesD7Chunk199_checked : compactSamplesD7Chunk199.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk199_component0 compactSamplesD7Chunk199_component1 compactSamplesD7Chunk199_component2 compactSamplesD7Chunk199_component3

def compactSamplesD7Chunk200 : List (CompactSampleData 7) := [
  ⟨⟨![18257, 18500, 18713, 19088, 19213, 20540, 22489], 38⟩, ⟨⟨29710000000, 29640000000⟩, ⟨30853333320, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28863254142⟩⟩⟩]

theorem compactSamplesD7Chunk200_component0_pos : compactSamplesD7Chunk200.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk200_component0_neg : compactSamplesD7Chunk200.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk200_component0 : compactSamplesD7Chunk200.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk200_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk200_component0_neg)

theorem compactSamplesD7Chunk200_component1_pos : compactSamplesD7Chunk200.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk200_component1_neg : compactSamplesD7Chunk200.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk200_component1 : compactSamplesD7Chunk200.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk200_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk200_component1_neg)

theorem compactSamplesD7Chunk200_component2_pos : compactSamplesD7Chunk200.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk200_component2_neg : compactSamplesD7Chunk200.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk200_component2 : compactSamplesD7Chunk200.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk200_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk200_component2_neg)

theorem compactSamplesD7Chunk200_component3_pos : compactSamplesD7Chunk200.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk200_component3_neg : compactSamplesD7Chunk200.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk200_component3 : compactSamplesD7Chunk200.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk200_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk200_component3_neg)

theorem compactSamplesD7Chunk200_checked : compactSamplesD7Chunk200.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk200_component0 compactSamplesD7Chunk200_component1 compactSamplesD7Chunk200_component2 compactSamplesD7Chunk200_component3

end Goldbach.DS6.Finite
