import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk277 : List (CompactSampleData 7) := [
  ⟨⟨![6607, 6644, 6681, 6940, 7088, 7998, 8442], 14⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

theorem compactSamplesD7Chunk277_component0_pos : compactSamplesD7Chunk277.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk277_component0_neg : compactSamplesD7Chunk277.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk277_component0 : compactSamplesD7Chunk277.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk277_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk277_component0_neg)

theorem compactSamplesD7Chunk277_component1_pos : compactSamplesD7Chunk277.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk277_component1_neg : compactSamplesD7Chunk277.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk277_component1 : compactSamplesD7Chunk277.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk277_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk277_component1_neg)

theorem compactSamplesD7Chunk277_component2_pos : compactSamplesD7Chunk277.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk277_component2_neg : compactSamplesD7Chunk277.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk277_component2 : compactSamplesD7Chunk277.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk277_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk277_component2_neg)

theorem compactSamplesD7Chunk277_component3_pos : compactSamplesD7Chunk277.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk277_component3_neg : compactSamplesD7Chunk277.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk277_component3 : compactSamplesD7Chunk277.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk277_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk277_component3_neg)

theorem compactSamplesD7Chunk277_checked : compactSamplesD7Chunk277.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk277_component0 compactSamplesD7Chunk277_component1 compactSamplesD7Chunk277_component2 compactSamplesD7Chunk277_component3

def compactSamplesD7Chunk278 : List (CompactSampleData 7) := [
  ⟨⟨![7071, 7182, 7219, 7330, 7441, 8564, 9193], 15⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

theorem compactSamplesD7Chunk278_component0_pos : compactSamplesD7Chunk278.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk278_component0_neg : compactSamplesD7Chunk278.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk278_component0 : compactSamplesD7Chunk278.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk278_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk278_component0_neg)

theorem compactSamplesD7Chunk278_component1_pos : compactSamplesD7Chunk278.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk278_component1_neg : compactSamplesD7Chunk278.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk278_component1 : compactSamplesD7Chunk278.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk278_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk278_component1_neg)

theorem compactSamplesD7Chunk278_component2_pos : compactSamplesD7Chunk278.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk278_component2_neg : compactSamplesD7Chunk278.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk278_component2 : compactSamplesD7Chunk278.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk278_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk278_component2_neg)

theorem compactSamplesD7Chunk278_component3_pos : compactSamplesD7Chunk278.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk278_component3_neg : compactSamplesD7Chunk278.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk278_component3 : compactSamplesD7Chunk278.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk278_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk278_component3_neg)

theorem compactSamplesD7Chunk278_checked : compactSamplesD7Chunk278.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk278_component0 compactSamplesD7Chunk278_component1 compactSamplesD7Chunk278_component2 compactSamplesD7Chunk278_component3

end Goldbach.DS6.Finite
