import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk267 : List (CompactSampleData 7) := [
  ⟨⟨![5642, 5716, 5790, 5864, 6197, 6866, 7125], 12⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk267_component0_pos : compactSamplesD7Chunk267.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk267_component0_neg : compactSamplesD7Chunk267.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk267_component0 : compactSamplesD7Chunk267.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk267_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk267_component0_neg)

theorem compactSamplesD7Chunk267_component1_pos : compactSamplesD7Chunk267.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk267_component1_neg : compactSamplesD7Chunk267.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk267_component1 : compactSamplesD7Chunk267.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk267_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk267_component1_neg)

theorem compactSamplesD7Chunk267_component2_pos : compactSamplesD7Chunk267.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk267_component2_neg : compactSamplesD7Chunk267.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk267_component2 : compactSamplesD7Chunk267.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk267_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk267_component2_neg)

theorem compactSamplesD7Chunk267_component3_pos : compactSamplesD7Chunk267.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk267_component3_neg : compactSamplesD7Chunk267.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk267_component3 : compactSamplesD7Chunk267.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk267_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk267_component3_neg)

theorem compactSamplesD7Chunk267_checked : compactSamplesD7Chunk267.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk267_component0 compactSamplesD7Chunk267_component1 compactSamplesD7Chunk267_component2 compactSamplesD7Chunk267_component3

def compactSamplesD7Chunk268 : List (CompactSampleData 7) := [
  ⟨⟨![7572, 7646, 7720, 7794, 8127, 9130, 9611], 16⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

theorem compactSamplesD7Chunk268_component0_pos : compactSamplesD7Chunk268.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk268_component0_neg : compactSamplesD7Chunk268.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk268_component0 : compactSamplesD7Chunk268.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk268_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk268_component0_neg)

theorem compactSamplesD7Chunk268_component1_pos : compactSamplesD7Chunk268.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk268_component1_neg : compactSamplesD7Chunk268.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk268_component1 : compactSamplesD7Chunk268.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk268_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk268_component1_neg)

theorem compactSamplesD7Chunk268_component2_pos : compactSamplesD7Chunk268.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk268_component2_neg : compactSamplesD7Chunk268.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk268_component2 : compactSamplesD7Chunk268.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk268_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk268_component2_neg)

theorem compactSamplesD7Chunk268_component3_pos : compactSamplesD7Chunk268.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk268_component3_neg : compactSamplesD7Chunk268.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk268_component3 : compactSamplesD7Chunk268.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk268_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk268_component3_neg)

theorem compactSamplesD7Chunk268_checked : compactSamplesD7Chunk268.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk268_component0 compactSamplesD7Chunk268_component1 compactSamplesD7Chunk268_component2 compactSamplesD7Chunk268_component3

end Goldbach.DS6.Finite
