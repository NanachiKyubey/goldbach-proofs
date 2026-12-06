import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk203 : List (CompactSampleData 7) := [
  ⟨⟨![21113, 21373, 21503, 21609, 23194, 24059, 25549], 44⟩, ⟨⟨29500000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29680000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

theorem compactSamplesD7Chunk203_component0_pos : compactSamplesD7Chunk203.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk203_component0_neg : compactSamplesD7Chunk203.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk203_component0 : compactSamplesD7Chunk203.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk203_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk203_component0_neg)

theorem compactSamplesD7Chunk203_component1_pos : compactSamplesD7Chunk203.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk203_component1_neg : compactSamplesD7Chunk203.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk203_component1 : compactSamplesD7Chunk203.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk203_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk203_component1_neg)

theorem compactSamplesD7Chunk203_component2_pos : compactSamplesD7Chunk203.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk203_component2_neg : compactSamplesD7Chunk203.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk203_component2 : compactSamplesD7Chunk203.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk203_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk203_component2_neg)

theorem compactSamplesD7Chunk203_component3_pos : compactSamplesD7Chunk203.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk203_component3_neg : compactSamplesD7Chunk203.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk203_component3 : compactSamplesD7Chunk203.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk203_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk203_component3_neg)

theorem compactSamplesD7Chunk203_checked : compactSamplesD7Chunk203.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk203_component0 compactSamplesD7Chunk203_component1 compactSamplesD7Chunk203_component2 compactSamplesD7Chunk203_component3

def compactSamplesD7Chunk204 : List (CompactSampleData 7) := [
  ⟨⟨![20037, 20325, 20469, 20805, 22252, 23015, 24297], 42⟩, ⟨⟨29540000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29650000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

theorem compactSamplesD7Chunk204_component0_pos : compactSamplesD7Chunk204.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk204_component0_neg : compactSamplesD7Chunk204.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk204_component0 : compactSamplesD7Chunk204.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk204_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk204_component0_neg)

theorem compactSamplesD7Chunk204_component1_pos : compactSamplesD7Chunk204.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk204_component1_neg : compactSamplesD7Chunk204.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk204_component1 : compactSamplesD7Chunk204.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk204_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk204_component1_neg)

theorem compactSamplesD7Chunk204_component2_pos : compactSamplesD7Chunk204.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk204_component2_neg : compactSamplesD7Chunk204.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk204_component2 : compactSamplesD7Chunk204.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk204_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk204_component2_neg)

theorem compactSamplesD7Chunk204_component3_pos : compactSamplesD7Chunk204.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk204_component3_neg : compactSamplesD7Chunk204.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk204_component3 : compactSamplesD7Chunk204.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk204_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk204_component3_neg)

theorem compactSamplesD7Chunk204_checked : compactSamplesD7Chunk204.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk204_component0 compactSamplesD7Chunk204_component1 compactSamplesD7Chunk204_component2 compactSamplesD7Chunk204_component3

end Goldbach.DS6.Finite
