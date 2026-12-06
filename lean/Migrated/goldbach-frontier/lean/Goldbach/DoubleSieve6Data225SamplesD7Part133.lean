import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk265 : List (CompactSampleData 7) := [
  ⟨⟨![8073, 8147, 8184, 8258, 8665, 9696, 10177], 17⟩, ⟨⟨24710000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24760000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

theorem compactSamplesD7Chunk265_component0_pos : compactSamplesD7Chunk265.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk265_component0_neg : compactSamplesD7Chunk265.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk265_component0 : compactSamplesD7Chunk265.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk265_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk265_component0_neg)

theorem compactSamplesD7Chunk265_component1_pos : compactSamplesD7Chunk265.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk265_component1_neg : compactSamplesD7Chunk265.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk265_component1 : compactSamplesD7Chunk265.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk265_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk265_component1_neg)

theorem compactSamplesD7Chunk265_component2_pos : compactSamplesD7Chunk265.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk265_component2_neg : compactSamplesD7Chunk265.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk265_component2 : compactSamplesD7Chunk265.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk265_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk265_component2_neg)

theorem compactSamplesD7Chunk265_component3_pos : compactSamplesD7Chunk265.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk265_component3_neg : compactSamplesD7Chunk265.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk265_component3 : compactSamplesD7Chunk265.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk265_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk265_component3_neg)

theorem compactSamplesD7Chunk265_checked : compactSamplesD7Chunk265.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk265_component0 compactSamplesD7Chunk265_component1 compactSamplesD7Chunk265_component2 compactSamplesD7Chunk265_component3

def compactSamplesD7Chunk266 : List (CompactSampleData 7) := [
  ⟨⟨![7572, 7646, 7683, 7831, 8201, 9130, 9537], 16⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

theorem compactSamplesD7Chunk266_component0_pos : compactSamplesD7Chunk266.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk266_component0_neg : compactSamplesD7Chunk266.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk266_component0 : compactSamplesD7Chunk266.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk266_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk266_component0_neg)

theorem compactSamplesD7Chunk266_component1_pos : compactSamplesD7Chunk266.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk266_component1_neg : compactSamplesD7Chunk266.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk266_component1 : compactSamplesD7Chunk266.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk266_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk266_component1_neg)

theorem compactSamplesD7Chunk266_component2_pos : compactSamplesD7Chunk266.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk266_component2_neg : compactSamplesD7Chunk266.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk266_component2 : compactSamplesD7Chunk266.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk266_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk266_component2_neg)

theorem compactSamplesD7Chunk266_component3_pos : compactSamplesD7Chunk266.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk266_component3_neg : compactSamplesD7Chunk266.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk266_component3 : compactSamplesD7Chunk266.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk266_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk266_component3_neg)

theorem compactSamplesD7Chunk266_checked : compactSamplesD7Chunk266.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk266_component0 compactSamplesD7Chunk266_component1 compactSamplesD7Chunk266_component2 compactSamplesD7Chunk266_component3

end Goldbach.DS6.Finite
