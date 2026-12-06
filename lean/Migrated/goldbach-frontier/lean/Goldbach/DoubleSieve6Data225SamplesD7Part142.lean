import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk283 : List (CompactSampleData 7) := [
  ⟨⟨![4677, 4714, 4751, 4973, 5047, 5734, 6104], 10⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

theorem compactSamplesD7Chunk283_component0_pos : compactSamplesD7Chunk283.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk283_component0_neg : compactSamplesD7Chunk283.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk283_component0 : compactSamplesD7Chunk283.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk283_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk283_component0_neg)

theorem compactSamplesD7Chunk283_component1_pos : compactSamplesD7Chunk283.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk283_component1_neg : compactSamplesD7Chunk283.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk283_component1 : compactSamplesD7Chunk283.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk283_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk283_component1_neg)

theorem compactSamplesD7Chunk283_component2_pos : compactSamplesD7Chunk283.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk283_component2_neg : compactSamplesD7Chunk283.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk283_component2 : compactSamplesD7Chunk283.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk283_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk283_component2_neg)

theorem compactSamplesD7Chunk283_component3_pos : compactSamplesD7Chunk283.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk283_component3_neg : compactSamplesD7Chunk283.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk283_component3 : compactSamplesD7Chunk283.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk283_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk283_component3_neg)

theorem compactSamplesD7Chunk283_checked : compactSamplesD7Chunk283.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk283_component0 compactSamplesD7Chunk283_component1 compactSamplesD7Chunk283_component2 compactSamplesD7Chunk283_component3

def compactSamplesD7Chunk284 : List (CompactSampleData 7) := [
  ⟨⟨![6570, 6681, 6718, 6866, 6940, 7998, 8627], 14⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

theorem compactSamplesD7Chunk284_component0_pos : compactSamplesD7Chunk284.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk284_component0_neg : compactSamplesD7Chunk284.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk284_component0 : compactSamplesD7Chunk284.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk284_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk284_component0_neg)

theorem compactSamplesD7Chunk284_component1_pos : compactSamplesD7Chunk284.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk284_component1_neg : compactSamplesD7Chunk284.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk284_component1 : compactSamplesD7Chunk284.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk284_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk284_component1_neg)

theorem compactSamplesD7Chunk284_component2_pos : compactSamplesD7Chunk284.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk284_component2_neg : compactSamplesD7Chunk284.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk284_component2 : compactSamplesD7Chunk284.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk284_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk284_component2_neg)

theorem compactSamplesD7Chunk284_component3_pos : compactSamplesD7Chunk284.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk284_component3_neg : compactSamplesD7Chunk284.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk284_component3 : compactSamplesD7Chunk284.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk284_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk284_component3_neg)

theorem compactSamplesD7Chunk284_checked : compactSamplesD7Chunk284.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk284_component0 compactSamplesD7Chunk284_component1 compactSamplesD7Chunk284_component2 compactSamplesD7Chunk284_component3

end Goldbach.DS6.Finite
