import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk275 : List (CompactSampleData 7) := [
  ⟨⟨![5178, 5252, 5289, 5363, 5807, 6300, 6411], 11⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

theorem compactSamplesD7Chunk275_component0_pos : compactSamplesD7Chunk275.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk275_component0_neg : compactSamplesD7Chunk275.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk275_component0 : compactSamplesD7Chunk275.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk275_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk275_component0_neg)

theorem compactSamplesD7Chunk275_component1_pos : compactSamplesD7Chunk275.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk275_component1_neg : compactSamplesD7Chunk275.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk275_component1 : compactSamplesD7Chunk275.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk275_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk275_component1_neg)

theorem compactSamplesD7Chunk275_component2_pos : compactSamplesD7Chunk275.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk275_component2_neg : compactSamplesD7Chunk275.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk275_component2 : compactSamplesD7Chunk275.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk275_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk275_component2_neg)

theorem compactSamplesD7Chunk275_component3_pos : compactSamplesD7Chunk275.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk275_component3_neg : compactSamplesD7Chunk275.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk275_component3 : compactSamplesD7Chunk275.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk275_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk275_component3_neg)

theorem compactSamplesD7Chunk275_checked : compactSamplesD7Chunk275.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk275_component0 compactSamplesD7Chunk275_component1 compactSamplesD7Chunk275_component2 compactSamplesD7Chunk275_component3

def compactSamplesD7Chunk276 : List (CompactSampleData 7) := [
  ⟨⟨![9502, 9539, 9576, 9835, 10020, 11394, 12134], 20⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk276_component0_pos : compactSamplesD7Chunk276.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk276_component0_neg : compactSamplesD7Chunk276.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk276_component0 : compactSamplesD7Chunk276.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk276_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk276_component0_neg)

theorem compactSamplesD7Chunk276_component1_pos : compactSamplesD7Chunk276.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk276_component1_neg : compactSamplesD7Chunk276.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk276_component1 : compactSamplesD7Chunk276.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk276_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk276_component1_neg)

theorem compactSamplesD7Chunk276_component2_pos : compactSamplesD7Chunk276.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk276_component2_neg : compactSamplesD7Chunk276.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk276_component2 : compactSamplesD7Chunk276.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk276_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk276_component2_neg)

theorem compactSamplesD7Chunk276_component3_pos : compactSamplesD7Chunk276.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk276_component3_neg : compactSamplesD7Chunk276.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk276_component3 : compactSamplesD7Chunk276.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk276_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk276_component3_neg)

theorem compactSamplesD7Chunk276_checked : compactSamplesD7Chunk276.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk276_component0 compactSamplesD7Chunk276_component1 compactSamplesD7Chunk276_component2 compactSamplesD7Chunk276_component3

end Goldbach.DS6.Finite
