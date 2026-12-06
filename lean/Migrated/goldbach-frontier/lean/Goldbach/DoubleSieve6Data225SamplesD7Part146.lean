import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk291 : List (CompactSampleData 7) := [
  ⟨⟨![5591, 5637, 5660, 5706, 6838, 6861, 6907], 12⟩, ⟨⟨20040000000, 20180000000⟩, ⟨20720000008, 20751111034⟩, ⟨19919999992, 19840000000⟩, ⟨19843333334, 19264396908⟩⟩⟩]

theorem compactSamplesD7Chunk291_component0_pos : compactSamplesD7Chunk291.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk291_component0_neg : compactSamplesD7Chunk291.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk291_component0 : compactSamplesD7Chunk291.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk291_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk291_component0_neg)

theorem compactSamplesD7Chunk291_component1_pos : compactSamplesD7Chunk291.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk291_component1_neg : compactSamplesD7Chunk291.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk291_component1 : compactSamplesD7Chunk291.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk291_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk291_component1_neg)

theorem compactSamplesD7Chunk291_component2_pos : compactSamplesD7Chunk291.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk291_component2_neg : compactSamplesD7Chunk291.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk291_component2 : compactSamplesD7Chunk291.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk291_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk291_component2_neg)

theorem compactSamplesD7Chunk291_component3_pos : compactSamplesD7Chunk291.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk291_component3_neg : compactSamplesD7Chunk291.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk291_component3 : compactSamplesD7Chunk291.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk291_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk291_component3_neg)

theorem compactSamplesD7Chunk291_checked : compactSamplesD7Chunk291.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk291_component0 compactSamplesD7Chunk291_component1 compactSamplesD7Chunk291_component2 compactSamplesD7Chunk291_component3

end Goldbach.DS6.Finite
