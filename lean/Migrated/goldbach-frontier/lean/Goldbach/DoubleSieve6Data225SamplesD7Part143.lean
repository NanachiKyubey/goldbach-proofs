import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk285 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7145, 7219, 7330, 7404, 8564, 9267], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25800000000, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24059008066⟩⟩⟩]

theorem compactSamplesD7Chunk285_component0_pos : compactSamplesD7Chunk285.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk285_component0_neg : compactSamplesD7Chunk285.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk285_component0 : compactSamplesD7Chunk285.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk285_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk285_component0_neg)

theorem compactSamplesD7Chunk285_component1_pos : compactSamplesD7Chunk285.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk285_component1_neg : compactSamplesD7Chunk285.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk285_component1 : compactSamplesD7Chunk285.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk285_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk285_component1_neg)

theorem compactSamplesD7Chunk285_component2_pos : compactSamplesD7Chunk285.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk285_component2_neg : compactSamplesD7Chunk285.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk285_component2 : compactSamplesD7Chunk285.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk285_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk285_component2_neg)

theorem compactSamplesD7Chunk285_component3_pos : compactSamplesD7Chunk285.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk285_component3_neg : compactSamplesD7Chunk285.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk285_component3 : compactSamplesD7Chunk285.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk285_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk285_component3_neg)

theorem compactSamplesD7Chunk285_checked : compactSamplesD7Chunk285.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk285_component0 compactSamplesD7Chunk285_component1 compactSamplesD7Chunk285_component2 compactSamplesD7Chunk285_component3

def compactSamplesD7Chunk286 : List (CompactSampleData 7) := [
  ⟨⟨![7572, 7646, 7683, 7794, 7868, 9130, 9907], 16⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

theorem compactSamplesD7Chunk286_component0_pos : compactSamplesD7Chunk286.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk286_component0_neg : compactSamplesD7Chunk286.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk286_component0 : compactSamplesD7Chunk286.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk286_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk286_component0_neg)

theorem compactSamplesD7Chunk286_component1_pos : compactSamplesD7Chunk286.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk286_component1_neg : compactSamplesD7Chunk286.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk286_component1 : compactSamplesD7Chunk286.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk286_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk286_component1_neg)

theorem compactSamplesD7Chunk286_component2_pos : compactSamplesD7Chunk286.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk286_component2_neg : compactSamplesD7Chunk286.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk286_component2 : compactSamplesD7Chunk286.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk286_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk286_component2_neg)

theorem compactSamplesD7Chunk286_component3_pos : compactSamplesD7Chunk286.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk286_component3_neg : compactSamplesD7Chunk286.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk286_component3 : compactSamplesD7Chunk286.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk286_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk286_component3_neg)

theorem compactSamplesD7Chunk286_checked : compactSamplesD7Chunk286.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk286_component0 compactSamplesD7Chunk286_component1 compactSamplesD7Chunk286_component2 compactSamplesD7Chunk286_component3

end Goldbach.DS6.Finite
