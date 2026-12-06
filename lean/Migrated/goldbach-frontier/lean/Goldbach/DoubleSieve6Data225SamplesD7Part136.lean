import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk271 : List (CompactSampleData 7) := [
  ⟨⟨![5605, 5753, 5790, 5864, 6271, 6866, 7051], 12⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk271_component0_pos : compactSamplesD7Chunk271.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk271_component0_neg : compactSamplesD7Chunk271.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk271_component0 : compactSamplesD7Chunk271.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk271_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk271_component0_neg)

theorem compactSamplesD7Chunk271_component1_pos : compactSamplesD7Chunk271.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk271_component1_neg : compactSamplesD7Chunk271.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk271_component1 : compactSamplesD7Chunk271.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk271_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk271_component1_neg)

theorem compactSamplesD7Chunk271_component2_pos : compactSamplesD7Chunk271.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk271_component2_neg : compactSamplesD7Chunk271.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk271_component2 : compactSamplesD7Chunk271.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk271_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk271_component2_neg)

theorem compactSamplesD7Chunk271_component3_pos : compactSamplesD7Chunk271.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk271_component3_neg : compactSamplesD7Chunk271.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk271_component3 : compactSamplesD7Chunk271.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk271_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk271_component3_neg)

theorem compactSamplesD7Chunk271_checked : compactSamplesD7Chunk271.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk271_component0 compactSamplesD7Chunk271_component1 compactSamplesD7Chunk271_component2 compactSamplesD7Chunk271_component3

def compactSamplesD7Chunk272 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7182, 7219, 7330, 7589, 8564, 9045], 15⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk272_component0_pos : compactSamplesD7Chunk272.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk272_component0_neg : compactSamplesD7Chunk272.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk272_component0 : compactSamplesD7Chunk272.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk272_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk272_component0_neg)

theorem compactSamplesD7Chunk272_component1_pos : compactSamplesD7Chunk272.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk272_component1_neg : compactSamplesD7Chunk272.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk272_component1 : compactSamplesD7Chunk272.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk272_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk272_component1_neg)

theorem compactSamplesD7Chunk272_component2_pos : compactSamplesD7Chunk272.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk272_component2_neg : compactSamplesD7Chunk272.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk272_component2 : compactSamplesD7Chunk272.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk272_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk272_component2_neg)

theorem compactSamplesD7Chunk272_component3_pos : compactSamplesD7Chunk272.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk272_component3_neg : compactSamplesD7Chunk272.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk272_component3 : compactSamplesD7Chunk272.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk272_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk272_component3_neg)

theorem compactSamplesD7Chunk272_checked : compactSamplesD7Chunk272.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk272_component0 compactSamplesD7Chunk272_component1 compactSamplesD7Chunk272_component2 compactSamplesD7Chunk272_component3

end Goldbach.DS6.Finite
