import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk225 : List (CompactSampleData 7) := [
  ⟨⟨![10267, 10385, 10775, 10988, 11150, 12004, 13631], 22⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29680000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

theorem compactSamplesD7Chunk225_component0_pos : compactSamplesD7Chunk225.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk225_component0_neg : compactSamplesD7Chunk225.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk225_component0 : compactSamplesD7Chunk225.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk225_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk225_component0_neg)

theorem compactSamplesD7Chunk225_component1_pos : compactSamplesD7Chunk225.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk225_component1_neg : compactSamplesD7Chunk225.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk225_component1 : compactSamplesD7Chunk225.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk225_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk225_component1_neg)

theorem compactSamplesD7Chunk225_component2_pos : compactSamplesD7Chunk225.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk225_component2_neg : compactSamplesD7Chunk225.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk225_component2 : compactSamplesD7Chunk225.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk225_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk225_component2_neg)

theorem compactSamplesD7Chunk225_component3_pos : compactSamplesD7Chunk225.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk225_component3_neg : compactSamplesD7Chunk225.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk225_component3 : compactSamplesD7Chunk225.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk225_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk225_component3_neg)

theorem compactSamplesD7Chunk225_checked : compactSamplesD7Chunk225.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk225_component0 compactSamplesD7Chunk225_component1 compactSamplesD7Chunk225_component2 compactSamplesD7Chunk225_component3

def compactSamplesD7Chunk226 : List (CompactSampleData 7) := [
  ⟨⟨![11872, 11990, 12167, 12380, 12542, 13498, 15551], 25⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29660000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

theorem compactSamplesD7Chunk226_component0_pos : compactSamplesD7Chunk226.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk226_component0_neg : compactSamplesD7Chunk226.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk226_component0 : compactSamplesD7Chunk226.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk226_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk226_component0_neg)

theorem compactSamplesD7Chunk226_component1_pos : compactSamplesD7Chunk226.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk226_component1_neg : compactSamplesD7Chunk226.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk226_component1 : compactSamplesD7Chunk226.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk226_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk226_component1_neg)

theorem compactSamplesD7Chunk226_component2_pos : compactSamplesD7Chunk226.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk226_component2_neg : compactSamplesD7Chunk226.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk226_component2 : compactSamplesD7Chunk226.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk226_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk226_component2_neg)

theorem compactSamplesD7Chunk226_component3_pos : compactSamplesD7Chunk226.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk226_component3_neg : compactSamplesD7Chunk226.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk226_component3 : compactSamplesD7Chunk226.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk226_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk226_component3_neg)

theorem compactSamplesD7Chunk226_checked : compactSamplesD7Chunk226.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk226_component0 compactSamplesD7Chunk226_component1 compactSamplesD7Chunk226_component2 compactSamplesD7Chunk226_component3

end Goldbach.DS6.Finite
