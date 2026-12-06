import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk173 : List (CompactSampleData 7) := [
  ⟨⟨![18846, 18915, 19490, 19642, 19808, 21339, 22360], 39⟩, ⟨⟨29510000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29650000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

theorem compactSamplesD7Chunk173_component0_pos : compactSamplesD7Chunk173.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk173_component0_neg : compactSamplesD7Chunk173.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk173_component0 : compactSamplesD7Chunk173.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk173_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk173_component0_neg)

theorem compactSamplesD7Chunk173_component1_pos : compactSamplesD7Chunk173.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk173_component1_neg : compactSamplesD7Chunk173.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk173_component1 : compactSamplesD7Chunk173.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk173_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk173_component1_neg)

theorem compactSamplesD7Chunk173_component2_pos : compactSamplesD7Chunk173.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk173_component2_neg : compactSamplesD7Chunk173.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk173_component2 : compactSamplesD7Chunk173.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk173_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk173_component2_neg)

theorem compactSamplesD7Chunk173_component3_pos : compactSamplesD7Chunk173.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk173_component3_neg : compactSamplesD7Chunk173.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk173_component3 : compactSamplesD7Chunk173.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk173_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk173_component3_neg)

theorem compactSamplesD7Chunk173_checked : compactSamplesD7Chunk173.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk173_component0 compactSamplesD7Chunk173_component1 compactSamplesD7Chunk173_component2 compactSamplesD7Chunk173_component3

def compactSamplesD7Chunk174 : List (CompactSampleData 7) := [
  ⟨⟨![13343, 13403, 13988, 14242, 14399, 15383, 16042], 28⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

theorem compactSamplesD7Chunk174_component0_pos : compactSamplesD7Chunk174.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk174_component0_neg : compactSamplesD7Chunk174.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk174_component0 : compactSamplesD7Chunk174.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk174_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk174_component0_neg)

theorem compactSamplesD7Chunk174_component1_pos : compactSamplesD7Chunk174.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk174_component1_neg : compactSamplesD7Chunk174.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk174_component1 : compactSamplesD7Chunk174.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk174_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk174_component1_neg)

theorem compactSamplesD7Chunk174_component2_pos : compactSamplesD7Chunk174.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk174_component2_neg : compactSamplesD7Chunk174.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk174_component2 : compactSamplesD7Chunk174.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk174_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk174_component2_neg)

theorem compactSamplesD7Chunk174_component3_pos : compactSamplesD7Chunk174.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk174_component3_neg : compactSamplesD7Chunk174.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk174_component3 : compactSamplesD7Chunk174.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk174_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk174_component3_neg)

theorem compactSamplesD7Chunk174_checked : compactSamplesD7Chunk174.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk174_component0 compactSamplesD7Chunk174_component1 compactSamplesD7Chunk174_component2 compactSamplesD7Chunk174_component3

end Goldbach.DS6.Finite
