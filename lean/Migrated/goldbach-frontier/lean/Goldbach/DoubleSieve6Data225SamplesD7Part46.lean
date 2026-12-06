import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk091 : List (CompactSampleData 7) := [
  ⟨⟨![11473, 11708, 11769, 12411, 12477, 13016, 13546], 24⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk091_component0_pos : compactSamplesD7Chunk091.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk091_component0_neg : compactSamplesD7Chunk091.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk091_component0 : compactSamplesD7Chunk091.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk091_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk091_component0_neg)

theorem compactSamplesD7Chunk091_component1_pos : compactSamplesD7Chunk091.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk091_component1_neg : compactSamplesD7Chunk091.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk091_component1 : compactSamplesD7Chunk091.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk091_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk091_component1_neg)

theorem compactSamplesD7Chunk091_component2_pos : compactSamplesD7Chunk091.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk091_component2_neg : compactSamplesD7Chunk091.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk091_component2 : compactSamplesD7Chunk091.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk091_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk091_component2_neg)

theorem compactSamplesD7Chunk091_component3_pos : compactSamplesD7Chunk091.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk091_component3_neg : compactSamplesD7Chunk091.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk091_component3 : compactSamplesD7Chunk091.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk091_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk091_component3_neg)

theorem compactSamplesD7Chunk091_checked : compactSamplesD7Chunk091.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk091_component0 compactSamplesD7Chunk091_component1 compactSamplesD7Chunk091_component2 compactSamplesD7Chunk091_component3

def compactSamplesD7Chunk092 : List (CompactSampleData 7) := [
  ⟨⟨![3276, 3507, 3535, 3549, 3577, 3808, 3948], 7⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk092_component0_pos : compactSamplesD7Chunk092.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk092_component0_neg : compactSamplesD7Chunk092.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk092_component0 : compactSamplesD7Chunk092.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk092_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk092_component0_neg)

theorem compactSamplesD7Chunk092_component1_pos : compactSamplesD7Chunk092.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk092_component1_neg : compactSamplesD7Chunk092.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk092_component1 : compactSamplesD7Chunk092.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk092_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk092_component1_neg)

theorem compactSamplesD7Chunk092_component2_pos : compactSamplesD7Chunk092.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk092_component2_neg : compactSamplesD7Chunk092.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk092_component2 : compactSamplesD7Chunk092.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk092_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk092_component2_neg)

theorem compactSamplesD7Chunk092_component3_pos : compactSamplesD7Chunk092.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk092_component3_neg : compactSamplesD7Chunk092.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk092_component3 : compactSamplesD7Chunk092.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk092_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk092_component3_neg)

theorem compactSamplesD7Chunk092_checked : compactSamplesD7Chunk092.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk092_component0 compactSamplesD7Chunk092_component1 compactSamplesD7Chunk092_component2 compactSamplesD7Chunk092_component3

end Goldbach.DS6.Finite
