import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk131 : List (CompactSampleData 7) := [
  ⟨⟨![7442, 7977, 7986, 8004, 8554, 8563, 9074], 16⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30706666656, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28879682706⟩⟩⟩]

theorem compactSamplesD7Chunk131_component0_pos : compactSamplesD7Chunk131.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk131_component0_neg : compactSamplesD7Chunk131.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk131_component0 : compactSamplesD7Chunk131.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk131_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk131_component0_neg)

theorem compactSamplesD7Chunk131_component1_pos : compactSamplesD7Chunk131.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk131_component1_neg : compactSamplesD7Chunk131.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk131_component1 : compactSamplesD7Chunk131.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk131_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk131_component1_neg)

theorem compactSamplesD7Chunk131_component2_pos : compactSamplesD7Chunk131.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk131_component2_neg : compactSamplesD7Chunk131.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk131_component2 : compactSamplesD7Chunk131.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk131_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk131_component2_neg)

theorem compactSamplesD7Chunk131_component3_pos : compactSamplesD7Chunk131.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk131_component3_neg : compactSamplesD7Chunk131.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk131_component3 : compactSamplesD7Chunk131.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk131_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk131_component3_neg)

theorem compactSamplesD7Chunk131_checked : compactSamplesD7Chunk131.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk131_component0 compactSamplesD7Chunk131_component1 compactSamplesD7Chunk131_component2 compactSamplesD7Chunk131_component3

def compactSamplesD7Chunk132 : List (CompactSampleData 7) := [
  ⟨⟨![15001, 15705, 16151, 16472, 16797, 16852, 18222], 32⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

theorem compactSamplesD7Chunk132_component0_pos : compactSamplesD7Chunk132.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk132_component0_neg : compactSamplesD7Chunk132.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk132_component0 : compactSamplesD7Chunk132.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk132_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk132_component0_neg)

theorem compactSamplesD7Chunk132_component1_pos : compactSamplesD7Chunk132.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk132_component1_neg : compactSamplesD7Chunk132.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk132_component1 : compactSamplesD7Chunk132.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk132_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk132_component1_neg)

theorem compactSamplesD7Chunk132_component2_pos : compactSamplesD7Chunk132.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk132_component2_neg : compactSamplesD7Chunk132.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk132_component2 : compactSamplesD7Chunk132.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk132_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk132_component2_neg)

theorem compactSamplesD7Chunk132_component3_pos : compactSamplesD7Chunk132.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk132_component3_neg : compactSamplesD7Chunk132.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk132_component3 : compactSamplesD7Chunk132.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk132_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk132_component3_neg)

theorem compactSamplesD7Chunk132_checked : compactSamplesD7Chunk132.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk132_component0 compactSamplesD7Chunk132_component1 compactSamplesD7Chunk132_component2 compactSamplesD7Chunk132_component3

end Goldbach.DS6.Finite
