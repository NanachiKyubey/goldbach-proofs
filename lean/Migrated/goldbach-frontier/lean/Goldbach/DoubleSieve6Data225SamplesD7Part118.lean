import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk235 : List (CompactSampleData 7) := [
  ⟨⟨![7182, 7219, 7367, 7404, 7478, 8564, 8786], 15⟩, ⟨⟨24710000000, 24890000000⟩, ⟨25613333328, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24088769962⟩⟩⟩]

theorem compactSamplesD7Chunk235_component0_pos : compactSamplesD7Chunk235.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk235_component0_neg : compactSamplesD7Chunk235.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk235_component0 : compactSamplesD7Chunk235.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk235_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk235_component0_neg)

theorem compactSamplesD7Chunk235_component1_pos : compactSamplesD7Chunk235.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk235_component1_neg : compactSamplesD7Chunk235.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk235_component1 : compactSamplesD7Chunk235.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk235_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk235_component1_neg)

theorem compactSamplesD7Chunk235_component2_pos : compactSamplesD7Chunk235.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk235_component2_neg : compactSamplesD7Chunk235.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk235_component2 : compactSamplesD7Chunk235.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk235_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk235_component2_neg)

theorem compactSamplesD7Chunk235_component3_pos : compactSamplesD7Chunk235.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk235_component3_neg : compactSamplesD7Chunk235.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk235_component3 : compactSamplesD7Chunk235.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk235_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk235_component3_neg)

theorem compactSamplesD7Chunk235_checked : compactSamplesD7Chunk235.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk235_component0 compactSamplesD7Chunk235_component1 compactSamplesD7Chunk235_component2 compactSamplesD7Chunk235_component3

def compactSamplesD7Chunk236 : List (CompactSampleData 7) := [
  ⟨⟨![6180, 6217, 6365, 6476, 6550, 7432, 7580], 13⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

theorem compactSamplesD7Chunk236_component0_pos : compactSamplesD7Chunk236.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk236_component0_neg : compactSamplesD7Chunk236.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk236_component0 : compactSamplesD7Chunk236.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk236_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk236_component0_neg)

theorem compactSamplesD7Chunk236_component1_pos : compactSamplesD7Chunk236.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk236_component1_neg : compactSamplesD7Chunk236.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk236_component1 : compactSamplesD7Chunk236.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk236_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk236_component1_neg)

theorem compactSamplesD7Chunk236_component2_pos : compactSamplesD7Chunk236.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk236_component2_neg : compactSamplesD7Chunk236.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk236_component2 : compactSamplesD7Chunk236.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk236_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk236_component2_neg)

theorem compactSamplesD7Chunk236_component3_pos : compactSamplesD7Chunk236.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk236_component3_neg : compactSamplesD7Chunk236.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk236_component3 : compactSamplesD7Chunk236.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk236_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk236_component3_neg)

theorem compactSamplesD7Chunk236_checked : compactSamplesD7Chunk236.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk236_component0 compactSamplesD7Chunk236_component1 compactSamplesD7Chunk236_component2 compactSamplesD7Chunk236_component3

end Goldbach.DS6.Finite
