import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk197 : List (CompactSampleData 7) := [
  ⟨⟨![7182, 7256, 7293, 7367, 7959, 8416, 8527], 15⟩, ⟨⟨29710000000, 29640000000⟩, ⟨30817777768, 30955555450⟩, ⟨29760000000, 29510000000⟩, ⟨29760000000, 28865317630⟩⟩⟩]

theorem compactSamplesD7Chunk197_component0_pos : compactSamplesD7Chunk197.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk197_component0_neg : compactSamplesD7Chunk197.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk197_component0 : compactSamplesD7Chunk197.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk197_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk197_component0_neg)

theorem compactSamplesD7Chunk197_component1_pos : compactSamplesD7Chunk197.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk197_component1_neg : compactSamplesD7Chunk197.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk197_component1 : compactSamplesD7Chunk197.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk197_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk197_component1_neg)

theorem compactSamplesD7Chunk197_component2_pos : compactSamplesD7Chunk197.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk197_component2_neg : compactSamplesD7Chunk197.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk197_component2 : compactSamplesD7Chunk197.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk197_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk197_component2_neg)

theorem compactSamplesD7Chunk197_component3_pos : compactSamplesD7Chunk197.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk197_component3_neg : compactSamplesD7Chunk197.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk197_component3 : compactSamplesD7Chunk197.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk197_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk197_component3_neg)

theorem compactSamplesD7Chunk197_checked : compactSamplesD7Chunk197.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk197_component0 compactSamplesD7Chunk197_component1 compactSamplesD7Chunk197_component2 compactSamplesD7Chunk197_component3

def compactSamplesD7Chunk198 : List (CompactSampleData 7) := [
  ⟨⟨![32378, 32508, 32726, 33979, 34210, 36232, 39167], 67⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

theorem compactSamplesD7Chunk198_component0_pos : compactSamplesD7Chunk198.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk198_component0_neg : compactSamplesD7Chunk198.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk198_component0 : compactSamplesD7Chunk198.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk198_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk198_component0_neg)

theorem compactSamplesD7Chunk198_component1_pos : compactSamplesD7Chunk198.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk198_component1_neg : compactSamplesD7Chunk198.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk198_component1 : compactSamplesD7Chunk198.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk198_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk198_component1_neg)

theorem compactSamplesD7Chunk198_component2_pos : compactSamplesD7Chunk198.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk198_component2_neg : compactSamplesD7Chunk198.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk198_component2 : compactSamplesD7Chunk198.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk198_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk198_component2_neg)

theorem compactSamplesD7Chunk198_component3_pos : compactSamplesD7Chunk198.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk198_component3_neg : compactSamplesD7Chunk198.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk198_component3 : compactSamplesD7Chunk198.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk198_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk198_component3_neg)

theorem compactSamplesD7Chunk198_checked : compactSamplesD7Chunk198.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk198_component0 compactSamplesD7Chunk198_component1 compactSamplesD7Chunk198_component2 compactSamplesD7Chunk198_component3

end Goldbach.DS6.Finite
