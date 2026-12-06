import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk257 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7182, 7219, 7441, 7589, 8564, 8934], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk257_component0_pos : compactSamplesD7Chunk257.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk257_component0_neg : compactSamplesD7Chunk257.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk257_component0 : compactSamplesD7Chunk257.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk257_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk257_component0_neg)

theorem compactSamplesD7Chunk257_component1_pos : compactSamplesD7Chunk257.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk257_component1_neg : compactSamplesD7Chunk257.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk257_component1 : compactSamplesD7Chunk257.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk257_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk257_component1_neg)

theorem compactSamplesD7Chunk257_component2_pos : compactSamplesD7Chunk257.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk257_component2_neg : compactSamplesD7Chunk257.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk257_component2 : compactSamplesD7Chunk257.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk257_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk257_component2_neg)

theorem compactSamplesD7Chunk257_component3_pos : compactSamplesD7Chunk257.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk257_component3_neg : compactSamplesD7Chunk257.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk257_component3 : compactSamplesD7Chunk257.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk257_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk257_component3_neg)

theorem compactSamplesD7Chunk257_checked : compactSamplesD7Chunk257.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk257_component0 compactSamplesD7Chunk257_component1 compactSamplesD7Chunk257_component2 compactSamplesD7Chunk257_component3

def compactSamplesD7Chunk258 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7256, 7293, 7330, 7441, 8564, 9045], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk258_component0_pos : compactSamplesD7Chunk258.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk258_component0_neg : compactSamplesD7Chunk258.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk258_component0 : compactSamplesD7Chunk258.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk258_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk258_component0_neg)

theorem compactSamplesD7Chunk258_component1_pos : compactSamplesD7Chunk258.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk258_component1_neg : compactSamplesD7Chunk258.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk258_component1 : compactSamplesD7Chunk258.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk258_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk258_component1_neg)

theorem compactSamplesD7Chunk258_component2_pos : compactSamplesD7Chunk258.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk258_component2_neg : compactSamplesD7Chunk258.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk258_component2 : compactSamplesD7Chunk258.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk258_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk258_component2_neg)

theorem compactSamplesD7Chunk258_component3_pos : compactSamplesD7Chunk258.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk258_component3_neg : compactSamplesD7Chunk258.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk258_component3 : compactSamplesD7Chunk258.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk258_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk258_component3_neg)

theorem compactSamplesD7Chunk258_checked : compactSamplesD7Chunk258.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk258_component0 compactSamplesD7Chunk258_component1 compactSamplesD7Chunk258_component2 compactSamplesD7Chunk258_component3

end Goldbach.DS6.Finite
