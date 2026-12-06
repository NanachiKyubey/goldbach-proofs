import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk219 : List (CompactSampleData 7) := [
  ⟨⟨![11233, 11427, 11524, 11718, 13248, 13472, 13778], 24⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30817777768, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28865317630⟩⟩⟩]

theorem compactSamplesD7Chunk219_component0_pos : compactSamplesD7Chunk219.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk219_component0_neg : compactSamplesD7Chunk219.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk219_component0 : compactSamplesD7Chunk219.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk219_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk219_component0_neg)

theorem compactSamplesD7Chunk219_component1_pos : compactSamplesD7Chunk219.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk219_component1_neg : compactSamplesD7Chunk219.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk219_component1 : compactSamplesD7Chunk219.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk219_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk219_component1_neg)

theorem compactSamplesD7Chunk219_component2_pos : compactSamplesD7Chunk219.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk219_component2_neg : compactSamplesD7Chunk219.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk219_component2 : compactSamplesD7Chunk219.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk219_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk219_component2_neg)

theorem compactSamplesD7Chunk219_component3_pos : compactSamplesD7Chunk219.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk219_component3_neg : compactSamplesD7Chunk219.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk219_component3 : compactSamplesD7Chunk219.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk219_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk219_component3_neg)

theorem compactSamplesD7Chunk219_checked : compactSamplesD7Chunk219.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk219_component0 compactSamplesD7Chunk219_component1 compactSamplesD7Chunk219_component2 compactSamplesD7Chunk219_component3

def compactSamplesD7Chunk220 : List (CompactSampleData 7) := [
  ⟨⟨![18559, 18684, 18897, 19911, 20073, 20918, 23358], 39⟩, ⟨⟨29570000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29670000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

theorem compactSamplesD7Chunk220_component0_pos : compactSamplesD7Chunk220.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk220_component0_neg : compactSamplesD7Chunk220.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk220_component0 : compactSamplesD7Chunk220.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk220_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk220_component0_neg)

theorem compactSamplesD7Chunk220_component1_pos : compactSamplesD7Chunk220.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk220_component1_neg : compactSamplesD7Chunk220.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk220_component1 : compactSamplesD7Chunk220.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk220_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk220_component1_neg)

theorem compactSamplesD7Chunk220_component2_pos : compactSamplesD7Chunk220.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk220_component2_neg : compactSamplesD7Chunk220.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk220_component2 : compactSamplesD7Chunk220.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk220_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk220_component2_neg)

theorem compactSamplesD7Chunk220_component3_pos : compactSamplesD7Chunk220.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk220_component3_neg : compactSamplesD7Chunk220.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk220_component3 : compactSamplesD7Chunk220.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk220_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk220_component3_neg)

theorem compactSamplesD7Chunk220_checked : compactSamplesD7Chunk220.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk220_component0 compactSamplesD7Chunk220_component1 compactSamplesD7Chunk220_component2 compactSamplesD7Chunk220_component3

end Goldbach.DS6.Finite
