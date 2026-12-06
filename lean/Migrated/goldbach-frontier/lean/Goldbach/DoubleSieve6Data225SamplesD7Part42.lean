import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk083 : List (CompactSampleData 7) := [
  ⟨⟨![17944, 18128, 18359, 18645, 19135, 20151, 20838], 37⟩, ⟨⟨34310000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34530000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

theorem compactSamplesD7Chunk083_component0_pos : compactSamplesD7Chunk083.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk083_component0_neg : compactSamplesD7Chunk083.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk083_component0 : compactSamplesD7Chunk083.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk083_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk083_component0_neg)

theorem compactSamplesD7Chunk083_component1_pos : compactSamplesD7Chunk083.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk083_component1_neg : compactSamplesD7Chunk083.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk083_component1 : compactSamplesD7Chunk083.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk083_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk083_component1_neg)

theorem compactSamplesD7Chunk083_component2_pos : compactSamplesD7Chunk083.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk083_component2_neg : compactSamplesD7Chunk083.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk083_component2 : compactSamplesD7Chunk083.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk083_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk083_component2_neg)

theorem compactSamplesD7Chunk083_component3_pos : compactSamplesD7Chunk083.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk083_component3_neg : compactSamplesD7Chunk083.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk083_component3 : compactSamplesD7Chunk083.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk083_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk083_component3_neg)

theorem compactSamplesD7Chunk083_checked : compactSamplesD7Chunk083.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk083_component0 compactSamplesD7Chunk083_component1 compactSamplesD7Chunk083_component2 compactSamplesD7Chunk083_component3

def compactSamplesD7Chunk084 : List (CompactSampleData 7) := [
  ⟨⟨![17362, 17565, 17787, 18235, 18738, 19655, 20258], 36⟩, ⟨⟨34350000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34500000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk084_component0_pos : compactSamplesD7Chunk084.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk084_component0_neg : compactSamplesD7Chunk084.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk084_component0 : compactSamplesD7Chunk084.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk084_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk084_component0_neg)

theorem compactSamplesD7Chunk084_component1_pos : compactSamplesD7Chunk084.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk084_component1_neg : compactSamplesD7Chunk084.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk084_component1 : compactSamplesD7Chunk084.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk084_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk084_component1_neg)

theorem compactSamplesD7Chunk084_component2_pos : compactSamplesD7Chunk084.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk084_component2_neg : compactSamplesD7Chunk084.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk084_component2 : compactSamplesD7Chunk084.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk084_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk084_component2_neg)

theorem compactSamplesD7Chunk084_component3_pos : compactSamplesD7Chunk084.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk084_component3_neg : compactSamplesD7Chunk084.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk084_component3 : compactSamplesD7Chunk084.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk084_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk084_component3_neg)

theorem compactSamplesD7Chunk084_checked : compactSamplesD7Chunk084.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk084_component0 compactSamplesD7Chunk084_component1 compactSamplesD7Chunk084_component2 compactSamplesD7Chunk084_component3

end Goldbach.DS6.Finite
