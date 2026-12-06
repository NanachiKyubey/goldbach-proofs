import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk033 : List (CompactSampleData 7) := [
  ⟨⟨![11794, 12461, 12514, 12620, 13390, 13443, 13778], 25⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk033_component0_pos : compactSamplesD7Chunk033.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk033_component0_neg : compactSamplesD7Chunk033.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk033_component0 : compactSamplesD7Chunk033.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk033_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk033_component0_neg)

theorem compactSamplesD7Chunk033_component1_pos : compactSamplesD7Chunk033.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk033_component1_neg : compactSamplesD7Chunk033.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk033_component1 : compactSamplesD7Chunk033.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk033_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk033_component1_neg)

theorem compactSamplesD7Chunk033_component2_pos : compactSamplesD7Chunk033.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk033_component2_neg : compactSamplesD7Chunk033.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk033_component2 : compactSamplesD7Chunk033.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk033_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk033_component2_neg)

theorem compactSamplesD7Chunk033_component3_pos : compactSamplesD7Chunk033.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk033_component3_neg : compactSamplesD7Chunk033.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk033_component3 : compactSamplesD7Chunk033.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk033_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk033_component3_neg)

theorem compactSamplesD7Chunk033_checked : compactSamplesD7Chunk033.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk033_component0 compactSamplesD7Chunk033_component1 compactSamplesD7Chunk033_component2 compactSamplesD7Chunk033_component3

def compactSamplesD7Chunk034 : List (CompactSampleData 7) := [
  ⟨⟨![13741, 14401, 14671, 14992, 15141, 15240, 16214], 29⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk034_component0_pos : compactSamplesD7Chunk034.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk034_component0_neg : compactSamplesD7Chunk034.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk034_component0 : compactSamplesD7Chunk034.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk034_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk034_component0_neg)

theorem compactSamplesD7Chunk034_component1_pos : compactSamplesD7Chunk034.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk034_component1_neg : compactSamplesD7Chunk034.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk034_component1 : compactSamplesD7Chunk034.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk034_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk034_component1_neg)

theorem compactSamplesD7Chunk034_component2_pos : compactSamplesD7Chunk034.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk034_component2_neg : compactSamplesD7Chunk034.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk034_component2 : compactSamplesD7Chunk034.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk034_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk034_component2_neg)

theorem compactSamplesD7Chunk034_component3_pos : compactSamplesD7Chunk034.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk034_component3_neg : compactSamplesD7Chunk034.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk034_component3 : compactSamplesD7Chunk034.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk034_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk034_component3_neg)

theorem compactSamplesD7Chunk034_checked : compactSamplesD7Chunk034.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk034_component0 compactSamplesD7Chunk034_component1 compactSamplesD7Chunk034_component2 compactSamplesD7Chunk034_component3

end Goldbach.DS6.Finite
