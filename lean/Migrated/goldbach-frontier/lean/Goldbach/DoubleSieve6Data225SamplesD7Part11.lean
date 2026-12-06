import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk021 : List (CompactSampleData 7) := [
  ⟨⟨![10206, 10426, 10624, 10800, 10998, 11218, 11328], 21⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

theorem compactSamplesD7Chunk021_component0_pos : compactSamplesD7Chunk021.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk021_component0_neg : compactSamplesD7Chunk021.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk021_component0 : compactSamplesD7Chunk021.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk021_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk021_component0_neg)

theorem compactSamplesD7Chunk021_component1_pos : compactSamplesD7Chunk021.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk021_component1_neg : compactSamplesD7Chunk021.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk021_component1 : compactSamplesD7Chunk021.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk021_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk021_component1_neg)

theorem compactSamplesD7Chunk021_component2_pos : compactSamplesD7Chunk021.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk021_component2_neg : compactSamplesD7Chunk021.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk021_component2 : compactSamplesD7Chunk021.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk021_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk021_component2_neg)

theorem compactSamplesD7Chunk021_component3_pos : compactSamplesD7Chunk021.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk021_component3_neg : compactSamplesD7Chunk021.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk021_component3 : compactSamplesD7Chunk021.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk021_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk021_component3_neg)

theorem compactSamplesD7Chunk021_checked : compactSamplesD7Chunk021.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk021_component0 compactSamplesD7Chunk021_component1 compactSamplesD7Chunk021_component2 compactSamplesD7Chunk021_component3

def compactSamplesD7Chunk022 : List (CompactSampleData 7) := [
  ⟨⟨![9190, 9410, 9652, 9740, 9982, 10202, 10224], 19⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

theorem compactSamplesD7Chunk022_component0_pos : compactSamplesD7Chunk022.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk022_component0_neg : compactSamplesD7Chunk022.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk022_component0 : compactSamplesD7Chunk022.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk022_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk022_component0_neg)

theorem compactSamplesD7Chunk022_component1_pos : compactSamplesD7Chunk022.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk022_component1_neg : compactSamplesD7Chunk022.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk022_component1 : compactSamplesD7Chunk022.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk022_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk022_component1_neg)

theorem compactSamplesD7Chunk022_component2_pos : compactSamplesD7Chunk022.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk022_component2_neg : compactSamplesD7Chunk022.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk022_component2 : compactSamplesD7Chunk022.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk022_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk022_component2_neg)

theorem compactSamplesD7Chunk022_component3_pos : compactSamplesD7Chunk022.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk022_component3_neg : compactSamplesD7Chunk022.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk022_component3 : compactSamplesD7Chunk022.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk022_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk022_component3_neg)

theorem compactSamplesD7Chunk022_checked : compactSamplesD7Chunk022.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk022_component0 compactSamplesD7Chunk022_component1 compactSamplesD7Chunk022_component2 compactSamplesD7Chunk022_component3

end Goldbach.DS6.Finite
