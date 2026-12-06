import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk135 : List (CompactSampleData 7) := [
  ⟨⟨![7974, 7983, 7992, 7995, 8001, 8581, 9074], 16⟩, ⟨⟨29440000000, 29640000000⟩, ⟨30533333320, 30955555450⟩, ⟨29760000000, 29660000000⟩, ⟨29760000000, 28902936670⟩⟩⟩]

theorem compactSamplesD7Chunk135_component0_pos : compactSamplesD7Chunk135.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk135_component0_neg : compactSamplesD7Chunk135.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk135_component0 : compactSamplesD7Chunk135.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk135_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk135_component0_neg)

theorem compactSamplesD7Chunk135_component1_pos : compactSamplesD7Chunk135.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk135_component1_neg : compactSamplesD7Chunk135.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk135_component1 : compactSamplesD7Chunk135.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk135_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk135_component1_neg)

theorem compactSamplesD7Chunk135_component2_pos : compactSamplesD7Chunk135.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk135_component2_neg : compactSamplesD7Chunk135.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk135_component2 : compactSamplesD7Chunk135.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk135_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk135_component2_neg)

theorem compactSamplesD7Chunk135_component3_pos : compactSamplesD7Chunk135.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk135_component3_neg : compactSamplesD7Chunk135.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk135_component3 : compactSamplesD7Chunk135.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk135_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk135_component3_neg)

theorem compactSamplesD7Chunk135_checked : compactSamplesD7Chunk135.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk135_component0 compactSamplesD7Chunk135_component1 compactSamplesD7Chunk135_component2 compactSamplesD7Chunk135_component3

def compactSamplesD7Chunk136 : List (CompactSampleData 7) := [
  ⟨⟨![5970, 5979, 5988, 6009, 6015, 6429, 6810], 12⟩, ⟨⟨29480000000, 29640000000⟩, ⟨30573333320, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28897976354⟩⟩⟩]

theorem compactSamplesD7Chunk136_component0_pos : compactSamplesD7Chunk136.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk136_component0_neg : compactSamplesD7Chunk136.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk136_component0 : compactSamplesD7Chunk136.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk136_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk136_component0_neg)

theorem compactSamplesD7Chunk136_component1_pos : compactSamplesD7Chunk136.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk136_component1_neg : compactSamplesD7Chunk136.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk136_component1 : compactSamplesD7Chunk136.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk136_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk136_component1_neg)

theorem compactSamplesD7Chunk136_component2_pos : compactSamplesD7Chunk136.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk136_component2_neg : compactSamplesD7Chunk136.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk136_component2 : compactSamplesD7Chunk136.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk136_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk136_component2_neg)

theorem compactSamplesD7Chunk136_component3_pos : compactSamplesD7Chunk136.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk136_component3_neg : compactSamplesD7Chunk136.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk136_component3 : compactSamplesD7Chunk136.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk136_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk136_component3_neg)

theorem compactSamplesD7Chunk136_checked : compactSamplesD7Chunk136.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk136_component0 compactSamplesD7Chunk136_component1 compactSamplesD7Chunk136_component2 compactSamplesD7Chunk136_component3

end Goldbach.DS6.Finite
