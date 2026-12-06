import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk115 : List (CompactSampleData 7) := [
  ⟨⟨![5132, 5146, 5174, 5960, 5974, 6002, 6212], 11⟩, ⟨⟨34410000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

theorem compactSamplesD7Chunk115_component0_pos : compactSamplesD7Chunk115.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk115_component0_neg : compactSamplesD7Chunk115.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk115_component0 : compactSamplesD7Chunk115.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk115_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk115_component0_neg)

theorem compactSamplesD7Chunk115_component1_pos : compactSamplesD7Chunk115.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk115_component1_neg : compactSamplesD7Chunk115.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk115_component1 : compactSamplesD7Chunk115.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk115_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk115_component1_neg)

theorem compactSamplesD7Chunk115_component2_pos : compactSamplesD7Chunk115.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk115_component2_neg : compactSamplesD7Chunk115.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk115_component2 : compactSamplesD7Chunk115.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk115_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk115_component2_neg)

theorem compactSamplesD7Chunk115_component3_pos : compactSamplesD7Chunk115.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk115_component3_neg : compactSamplesD7Chunk115.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk115_component3 : compactSamplesD7Chunk115.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk115_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk115_component3_neg)

theorem compactSamplesD7Chunk115_checked : compactSamplesD7Chunk115.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk115_component0 compactSamplesD7Chunk115_component1 compactSamplesD7Chunk115_component2 compactSamplesD7Chunk115_component3

def compactSamplesD7Chunk116 : List (CompactSampleData 7) := [
  ⟨⟨![9441, 9487, 10369, 10415, 10438, 10484, 11366], 20⟩, ⟨⟨29480000000, 29640000000⟩, ⟨30573333320, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28897976354⟩⟩⟩]

theorem compactSamplesD7Chunk116_component0_pos : compactSamplesD7Chunk116.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk116_component0_neg : compactSamplesD7Chunk116.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk116_component0 : compactSamplesD7Chunk116.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk116_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk116_component0_neg)

theorem compactSamplesD7Chunk116_component1_pos : compactSamplesD7Chunk116.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk116_component1_neg : compactSamplesD7Chunk116.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk116_component1 : compactSamplesD7Chunk116.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk116_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk116_component1_neg)

theorem compactSamplesD7Chunk116_component2_pos : compactSamplesD7Chunk116.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk116_component2_neg : compactSamplesD7Chunk116.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk116_component2 : compactSamplesD7Chunk116.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk116_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk116_component2_neg)

theorem compactSamplesD7Chunk116_component3_pos : compactSamplesD7Chunk116.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk116_component3_neg : compactSamplesD7Chunk116.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk116_component3 : compactSamplesD7Chunk116.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk116_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk116_component3_neg)

theorem compactSamplesD7Chunk116_checked : compactSamplesD7Chunk116.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk116_component0 compactSamplesD7Chunk116_component1 compactSamplesD7Chunk116_component2 compactSamplesD7Chunk116_component3

end Goldbach.DS6.Finite
