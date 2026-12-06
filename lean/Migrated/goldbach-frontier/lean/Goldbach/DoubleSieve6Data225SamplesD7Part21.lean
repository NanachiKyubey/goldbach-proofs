import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk041 : List (CompactSampleData 7) := [
  ⟨⟨![18556, 18600, 18996, 19348, 19810, 20514, 20976], 38⟩, ⟨⟨34360000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34480000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

theorem compactSamplesD7Chunk041_component0_pos : compactSamplesD7Chunk041.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk041_component0_neg : compactSamplesD7Chunk041.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk041_component0 : compactSamplesD7Chunk041.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk041_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk041_component0_neg)

theorem compactSamplesD7Chunk041_component1_pos : compactSamplesD7Chunk041.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk041_component1_neg : compactSamplesD7Chunk041.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk041_component1 : compactSamplesD7Chunk041.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk041_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk041_component1_neg)

theorem compactSamplesD7Chunk041_component2_pos : compactSamplesD7Chunk041.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk041_component2_neg : compactSamplesD7Chunk041.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk041_component2 : compactSamplesD7Chunk041.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk041_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk041_component2_neg)

theorem compactSamplesD7Chunk041_component3_pos : compactSamplesD7Chunk041.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk041_component3_neg : compactSamplesD7Chunk041.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk041_component3 : compactSamplesD7Chunk041.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk041_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk041_component3_neg)

theorem compactSamplesD7Chunk041_checked : compactSamplesD7Chunk041.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk041_component0 compactSamplesD7Chunk041_component1 compactSamplesD7Chunk041_component2 compactSamplesD7Chunk041_component3

def compactSamplesD7Chunk042 : List (CompactSampleData 7) := [
  ⟨⟨![14116, 14160, 14600, 14688, 15194, 15722, 15920], 29⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk042_component0_pos : compactSamplesD7Chunk042.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk042_component0_neg : compactSamplesD7Chunk042.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk042_component0 : compactSamplesD7Chunk042.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk042_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk042_component0_neg)

theorem compactSamplesD7Chunk042_component1_pos : compactSamplesD7Chunk042.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk042_component1_neg : compactSamplesD7Chunk042.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk042_component1 : compactSamplesD7Chunk042.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk042_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk042_component1_neg)

theorem compactSamplesD7Chunk042_component2_pos : compactSamplesD7Chunk042.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk042_component2_neg : compactSamplesD7Chunk042.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk042_component2 : compactSamplesD7Chunk042.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk042_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk042_component2_neg)

theorem compactSamplesD7Chunk042_component3_pos : compactSamplesD7Chunk042.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk042_component3_neg : compactSamplesD7Chunk042.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk042_component3 : compactSamplesD7Chunk042.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk042_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk042_component3_neg)

theorem compactSamplesD7Chunk042_checked : compactSamplesD7Chunk042.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk042_component0 compactSamplesD7Chunk042_component1 compactSamplesD7Chunk042_component2 compactSamplesD7Chunk042_component3

end Goldbach.DS6.Finite
