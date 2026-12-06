import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk023 : List (CompactSampleData 7) := [
  ⟨⟨![14852, 15141, 15920, 16054, 16099, 16388, 17146], 31⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

theorem compactSamplesD7Chunk023_component0_pos : compactSamplesD7Chunk023.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk023_component0_neg : compactSamplesD7Chunk023.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk023_component0 : compactSamplesD7Chunk023.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk023_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk023_component0_neg)

theorem compactSamplesD7Chunk023_component1_pos : compactSamplesD7Chunk023.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk023_component1_neg : compactSamplesD7Chunk023.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk023_component1 : compactSamplesD7Chunk023.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk023_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk023_component1_neg)

theorem compactSamplesD7Chunk023_component2_pos : compactSamplesD7Chunk023.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk023_component2_neg : compactSamplesD7Chunk023.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk023_component2 : compactSamplesD7Chunk023.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk023_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk023_component2_neg)

theorem compactSamplesD7Chunk023_component3_pos : compactSamplesD7Chunk023.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk023_component3_neg : compactSamplesD7Chunk023.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk023_component3 : compactSamplesD7Chunk023.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk023_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk023_component3_neg)

theorem compactSamplesD7Chunk023_checked : compactSamplesD7Chunk023.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk023_component0 compactSamplesD7Chunk023_component1 compactSamplesD7Chunk023_component2 compactSamplesD7Chunk023_component3

def compactSamplesD7Chunk024 : List (CompactSampleData 7) := [
  ⟨⟨![14785, 15074, 15853, 16121, 16166, 16455, 17146], 31⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

theorem compactSamplesD7Chunk024_component0_pos : compactSamplesD7Chunk024.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk024_component0_neg : compactSamplesD7Chunk024.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk024_component0 : compactSamplesD7Chunk024.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk024_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk024_component0_neg)

theorem compactSamplesD7Chunk024_component1_pos : compactSamplesD7Chunk024.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk024_component1_neg : compactSamplesD7Chunk024.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk024_component1 : compactSamplesD7Chunk024.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk024_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk024_component1_neg)

theorem compactSamplesD7Chunk024_component2_pos : compactSamplesD7Chunk024.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk024_component2_neg : compactSamplesD7Chunk024.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk024_component2 : compactSamplesD7Chunk024.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk024_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk024_component2_neg)

theorem compactSamplesD7Chunk024_component3_pos : compactSamplesD7Chunk024.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk024_component3_neg : compactSamplesD7Chunk024.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk024_component3 : compactSamplesD7Chunk024.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk024_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk024_component3_neg)

theorem compactSamplesD7Chunk024_checked : compactSamplesD7Chunk024.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk024_component0 compactSamplesD7Chunk024_component1 compactSamplesD7Chunk024_component2 compactSamplesD7Chunk024_component3

end Goldbach.DS6.Finite
