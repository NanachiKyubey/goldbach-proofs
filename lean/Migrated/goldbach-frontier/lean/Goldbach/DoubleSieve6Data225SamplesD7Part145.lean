import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk289 : List (CompactSampleData 7) := [
  ⟨⟨![6069, 6180, 6254, 6291, 6365, 7432, 8209], 13⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24760000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

theorem compactSamplesD7Chunk289_component0_pos : compactSamplesD7Chunk289.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk289_component0_neg : compactSamplesD7Chunk289.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk289_component0 : compactSamplesD7Chunk289.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk289_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk289_component0_neg)

theorem compactSamplesD7Chunk289_component1_pos : compactSamplesD7Chunk289.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk289_component1_neg : compactSamplesD7Chunk289.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk289_component1 : compactSamplesD7Chunk289.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk289_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk289_component1_neg)

theorem compactSamplesD7Chunk289_component2_pos : compactSamplesD7Chunk289.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk289_component2_neg : compactSamplesD7Chunk289.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk289_component2 : compactSamplesD7Chunk289.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk289_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk289_component2_neg)

theorem compactSamplesD7Chunk289_component3_pos : compactSamplesD7Chunk289.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk289_component3_neg : compactSamplesD7Chunk289.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk289_component3 : compactSamplesD7Chunk289.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk289_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk289_component3_neg)

theorem compactSamplesD7Chunk289_checked : compactSamplesD7Chunk289.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk289_component0 compactSamplesD7Chunk289_component1 compactSamplesD7Chunk289_component2 compactSamplesD7Chunk289_component3

def compactSamplesD7Chunk290 : List (CompactSampleData 7) := [
  ⟨⟨![5141, 5178, 5252, 5289, 5363, 6300, 7077], 11⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24800000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

theorem compactSamplesD7Chunk290_component0_pos : compactSamplesD7Chunk290.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk290_component0_neg : compactSamplesD7Chunk290.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk290_component0 : compactSamplesD7Chunk290.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk290_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk290_component0_neg)

theorem compactSamplesD7Chunk290_component1_pos : compactSamplesD7Chunk290.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk290_component1_neg : compactSamplesD7Chunk290.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk290_component1 : compactSamplesD7Chunk290.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk290_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk290_component1_neg)

theorem compactSamplesD7Chunk290_component2_pos : compactSamplesD7Chunk290.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk290_component2_neg : compactSamplesD7Chunk290.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk290_component2 : compactSamplesD7Chunk290.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk290_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk290_component2_neg)

theorem compactSamplesD7Chunk290_component3_pos : compactSamplesD7Chunk290.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk290_component3_neg : compactSamplesD7Chunk290.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk290_component3 : compactSamplesD7Chunk290.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk290_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk290_component3_neg)

theorem compactSamplesD7Chunk290_checked : compactSamplesD7Chunk290.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk290_component0 compactSamplesD7Chunk290_component1 compactSamplesD7Chunk290_component2 compactSamplesD7Chunk290_component3

end Goldbach.DS6.Finite
