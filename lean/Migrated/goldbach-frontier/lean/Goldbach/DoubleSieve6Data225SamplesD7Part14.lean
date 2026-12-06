import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk027 : List (CompactSampleData 7) := [
  ⟨⟨![12436, 13037, 13068, 13162, 13750, 13803, 14344], 26⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

theorem compactSamplesD7Chunk027_component0_pos : compactSamplesD7Chunk027.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk027_component0_neg : compactSamplesD7Chunk027.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk027_component0 : compactSamplesD7Chunk027.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk027_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk027_component0_neg)

theorem compactSamplesD7Chunk027_component1_pos : compactSamplesD7Chunk027.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk027_component1_neg : compactSamplesD7Chunk027.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk027_component1 : compactSamplesD7Chunk027.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk027_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk027_component1_neg)

theorem compactSamplesD7Chunk027_component2_pos : compactSamplesD7Chunk027.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk027_component2_neg : compactSamplesD7Chunk027.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk027_component2 : compactSamplesD7Chunk027.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk027_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk027_component2_neg)

theorem compactSamplesD7Chunk027_component3_pos : compactSamplesD7Chunk027.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk027_component3_neg : compactSamplesD7Chunk027.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk027_component3 : compactSamplesD7Chunk027.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk027_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk027_component3_neg)

theorem compactSamplesD7Chunk027_checked : compactSamplesD7Chunk027.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk027_component0 compactSamplesD7Chunk027_component1 compactSamplesD7Chunk027_component2 compactSamplesD7Chunk027_component3

def compactSamplesD7Chunk028 : List (CompactSampleData 7) := [
  ⟨⟨![12383, 12984, 13015, 13215, 13803, 13856, 14344], 26⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

theorem compactSamplesD7Chunk028_component0_pos : compactSamplesD7Chunk028.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk028_component0_neg : compactSamplesD7Chunk028.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk028_component0 : compactSamplesD7Chunk028.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk028_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk028_component0_neg)

theorem compactSamplesD7Chunk028_component1_pos : compactSamplesD7Chunk028.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk028_component1_neg : compactSamplesD7Chunk028.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk028_component1 : compactSamplesD7Chunk028.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk028_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk028_component1_neg)

theorem compactSamplesD7Chunk028_component2_pos : compactSamplesD7Chunk028.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk028_component2_neg : compactSamplesD7Chunk028.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk028_component2 : compactSamplesD7Chunk028.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk028_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk028_component2_neg)

theorem compactSamplesD7Chunk028_component3_pos : compactSamplesD7Chunk028.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk028_component3_neg : compactSamplesD7Chunk028.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk028_component3 : compactSamplesD7Chunk028.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk028_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk028_component3_neg)

theorem compactSamplesD7Chunk028_checked : compactSamplesD7Chunk028.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk028_component0 compactSamplesD7Chunk028_component1 compactSamplesD7Chunk028_component2 compactSamplesD7Chunk028_component3

end Goldbach.DS6.Finite
