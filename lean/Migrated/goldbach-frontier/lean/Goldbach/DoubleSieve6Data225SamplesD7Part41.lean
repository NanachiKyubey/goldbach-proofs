import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk081 : List (CompactSampleData 7) := [
  ⟨⟨![13333, 13437, 14060, 14268, 14631, 15317, 15754], 28⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk081_component0_pos : compactSamplesD7Chunk081.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk081_component0_neg : compactSamplesD7Chunk081.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk081_component0 : compactSamplesD7Chunk081.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk081_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk081_component0_neg)

theorem compactSamplesD7Chunk081_component1_pos : compactSamplesD7Chunk081.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk081_component1_neg : compactSamplesD7Chunk081.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk081_component1 : compactSamplesD7Chunk081.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk081_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk081_component1_neg)

theorem compactSamplesD7Chunk081_component2_pos : compactSamplesD7Chunk081.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk081_component2_neg : compactSamplesD7Chunk081.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk081_component2 : compactSamplesD7Chunk081.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk081_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk081_component2_neg)

theorem compactSamplesD7Chunk081_component3_pos : compactSamplesD7Chunk081.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk081_component3_neg : compactSamplesD7Chunk081.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk081_component3 : compactSamplesD7Chunk081.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk081_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk081_component3_neg)

theorem compactSamplesD7Chunk081_checked : compactSamplesD7Chunk081.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk081_component0 compactSamplesD7Chunk081_component1 compactSamplesD7Chunk081_component2 compactSamplesD7Chunk081_component3

def compactSamplesD7Chunk082 : List (CompactSampleData 7) := [
  ⟨⟨![10754, 10858, 11684, 11892, 11996, 12696, 12920], 23⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk082_component0_pos : compactSamplesD7Chunk082.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk082_component0_neg : compactSamplesD7Chunk082.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk082_component0 : compactSamplesD7Chunk082.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk082_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk082_component0_neg)

theorem compactSamplesD7Chunk082_component1_pos : compactSamplesD7Chunk082.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk082_component1_neg : compactSamplesD7Chunk082.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk082_component1 : compactSamplesD7Chunk082.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk082_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk082_component1_neg)

theorem compactSamplesD7Chunk082_component2_pos : compactSamplesD7Chunk082.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk082_component2_neg : compactSamplesD7Chunk082.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk082_component2 : compactSamplesD7Chunk082.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk082_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk082_component2_neg)

theorem compactSamplesD7Chunk082_component3_pos : compactSamplesD7Chunk082.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk082_component3_neg : compactSamplesD7Chunk082.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk082_component3 : compactSamplesD7Chunk082.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk082_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk082_component3_neg)

theorem compactSamplesD7Chunk082_checked : compactSamplesD7Chunk082.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk082_component0 compactSamplesD7Chunk082_component1 compactSamplesD7Chunk082_component2 compactSamplesD7Chunk082_component3

end Goldbach.DS6.Finite
