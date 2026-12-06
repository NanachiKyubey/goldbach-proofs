import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk113 : List (CompactSampleData 7) := [
  ⟨⟨![4218, 4232, 4260, 4842, 4870, 4898, 5080], 9⟩, ⟨⟨34460000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34430000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

theorem compactSamplesD7Chunk113_component0_pos : compactSamplesD7Chunk113.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk113_component0_neg : compactSamplesD7Chunk113.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk113_component0 : compactSamplesD7Chunk113.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk113_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk113_component0_neg)

theorem compactSamplesD7Chunk113_component1_pos : compactSamplesD7Chunk113.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk113_component1_neg : compactSamplesD7Chunk113.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk113_component1 : compactSamplesD7Chunk113.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk113_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk113_component1_neg)

theorem compactSamplesD7Chunk113_component2_pos : compactSamplesD7Chunk113.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk113_component2_neg : compactSamplesD7Chunk113.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk113_component2 : compactSamplesD7Chunk113.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk113_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk113_component2_neg)

theorem compactSamplesD7Chunk113_component3_pos : compactSamplesD7Chunk113.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk113_component3_neg : compactSamplesD7Chunk113.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk113_component3 : compactSamplesD7Chunk113.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk113_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk113_component3_neg)

theorem compactSamplesD7Chunk113_checked : compactSamplesD7Chunk113.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk113_component0 compactSamplesD7Chunk113_component1 compactSamplesD7Chunk113_component2 compactSamplesD7Chunk113_component3

def compactSamplesD7Chunk114 : List (CompactSampleData 7) := [
  ⟨⟨![12647, 12929, 13070, 13352, 14904, 15100, 15198], 27⟩, ⟨⟨34410000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

theorem compactSamplesD7Chunk114_component0_pos : compactSamplesD7Chunk114.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk114_component0_neg : compactSamplesD7Chunk114.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk114_component0 : compactSamplesD7Chunk114.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk114_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk114_component0_neg)

theorem compactSamplesD7Chunk114_component1_pos : compactSamplesD7Chunk114.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk114_component1_neg : compactSamplesD7Chunk114.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk114_component1 : compactSamplesD7Chunk114.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk114_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk114_component1_neg)

theorem compactSamplesD7Chunk114_component2_pos : compactSamplesD7Chunk114.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk114_component2_neg : compactSamplesD7Chunk114.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk114_component2 : compactSamplesD7Chunk114.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk114_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk114_component2_neg)

theorem compactSamplesD7Chunk114_component3_pos : compactSamplesD7Chunk114.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk114_component3_neg : compactSamplesD7Chunk114.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk114_component3 : compactSamplesD7Chunk114.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk114_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk114_component3_neg)

theorem compactSamplesD7Chunk114_checked : compactSamplesD7Chunk114.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk114_component0 compactSamplesD7Chunk114_component1 compactSamplesD7Chunk114_component2 compactSamplesD7Chunk114_component3

end Goldbach.DS6.Finite
