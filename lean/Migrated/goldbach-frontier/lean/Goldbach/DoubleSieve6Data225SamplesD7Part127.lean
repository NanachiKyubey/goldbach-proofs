import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk253 : List (CompactSampleData 7) := [
  ⟨⟨![9966, 10040, 10188, 10373, 10669, 11960, 12404], 21⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk253_component0_pos : compactSamplesD7Chunk253.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk253_component0_neg : compactSamplesD7Chunk253.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk253_component0 : compactSamplesD7Chunk253.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk253_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk253_component0_neg)

theorem compactSamplesD7Chunk253_component1_pos : compactSamplesD7Chunk253.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk253_component1_neg : compactSamplesD7Chunk253.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk253_component1 : compactSamplesD7Chunk253.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk253_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk253_component1_neg)

theorem compactSamplesD7Chunk253_component2_pos : compactSamplesD7Chunk253.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk253_component2_neg : compactSamplesD7Chunk253.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk253_component2 : compactSamplesD7Chunk253.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk253_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk253_component2_neg)

theorem compactSamplesD7Chunk253_component3_pos : compactSamplesD7Chunk253.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk253_component3_neg : compactSamplesD7Chunk253.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk253_component3 : compactSamplesD7Chunk253.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk253_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk253_component3_neg)

theorem compactSamplesD7Chunk253_checked : compactSamplesD7Chunk253.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk253_component0 compactSamplesD7Chunk253_component1 compactSamplesD7Chunk253_component2 compactSamplesD7Chunk253_component3

def compactSamplesD7Chunk254 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7145, 7330, 7404, 7663, 8564, 8823], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk254_component0_pos : compactSamplesD7Chunk254.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk254_component0_neg : compactSamplesD7Chunk254.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk254_component0 : compactSamplesD7Chunk254.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk254_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk254_component0_neg)

theorem compactSamplesD7Chunk254_component1_pos : compactSamplesD7Chunk254.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk254_component1_neg : compactSamplesD7Chunk254.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk254_component1 : compactSamplesD7Chunk254.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk254_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk254_component1_neg)

theorem compactSamplesD7Chunk254_component2_pos : compactSamplesD7Chunk254.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk254_component2_neg : compactSamplesD7Chunk254.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk254_component2 : compactSamplesD7Chunk254.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk254_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk254_component2_neg)

theorem compactSamplesD7Chunk254_component3_pos : compactSamplesD7Chunk254.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk254_component3_neg : compactSamplesD7Chunk254.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk254_component3 : compactSamplesD7Chunk254.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk254_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk254_component3_neg)

theorem compactSamplesD7Chunk254_checked : compactSamplesD7Chunk254.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk254_component0 compactSamplesD7Chunk254_component1 compactSamplesD7Chunk254_component2 compactSamplesD7Chunk254_component3

end Goldbach.DS6.Finite
