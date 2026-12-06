import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk207 : List (CompactSampleData 7) := [
  ⟨⟨![16025, 16303, 16683, 17055, 17897, 18622, 19815], 34⟩, ⟨⟨29580000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29630000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

theorem compactSamplesD7Chunk207_component0_pos : compactSamplesD7Chunk207.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk207_component0_neg : compactSamplesD7Chunk207.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk207_component0 : compactSamplesD7Chunk207.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk207_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk207_component0_neg)

theorem compactSamplesD7Chunk207_component1_pos : compactSamplesD7Chunk207.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk207_component1_neg : compactSamplesD7Chunk207.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk207_component1 : compactSamplesD7Chunk207.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk207_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk207_component1_neg)

theorem compactSamplesD7Chunk207_component2_pos : compactSamplesD7Chunk207.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk207_component2_neg : compactSamplesD7Chunk207.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk207_component2 : compactSamplesD7Chunk207.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk207_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk207_component2_neg)

theorem compactSamplesD7Chunk207_component3_pos : compactSamplesD7Chunk207.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk207_component3_neg : compactSamplesD7Chunk207.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk207_component3 : compactSamplesD7Chunk207.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk207_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk207_component3_neg)

theorem compactSamplesD7Chunk207_checked : compactSamplesD7Chunk207.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk207_component0 compactSamplesD7Chunk207_component1 compactSamplesD7Chunk207_component2 compactSamplesD7Chunk207_component3

def compactSamplesD7Chunk208 : List (CompactSampleData 7) := [
  ⟨⟨![15001, 15307, 15844, 16074, 16991, 17456, 18527], 32⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30795555544, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28869246202⟩⟩⟩]

theorem compactSamplesD7Chunk208_component0_pos : compactSamplesD7Chunk208.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk208_component0_neg : compactSamplesD7Chunk208.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk208_component0 : compactSamplesD7Chunk208.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk208_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk208_component0_neg)

theorem compactSamplesD7Chunk208_component1_pos : compactSamplesD7Chunk208.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk208_component1_neg : compactSamplesD7Chunk208.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk208_component1 : compactSamplesD7Chunk208.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk208_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk208_component1_neg)

theorem compactSamplesD7Chunk208_component2_pos : compactSamplesD7Chunk208.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk208_component2_neg : compactSamplesD7Chunk208.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk208_component2 : compactSamplesD7Chunk208.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk208_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk208_component2_neg)

theorem compactSamplesD7Chunk208_component3_pos : compactSamplesD7Chunk208.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk208_component3_neg : compactSamplesD7Chunk208.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk208_component3 : compactSamplesD7Chunk208.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk208_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk208_component3_neg)

theorem compactSamplesD7Chunk208_checked : compactSamplesD7Chunk208.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk208_component0 compactSamplesD7Chunk208_component1 compactSamplesD7Chunk208_component2 compactSamplesD7Chunk208_component3

end Goldbach.DS6.Finite
