import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk191 : List (CompactSampleData 7) := [
  ⟨⟨![25734, 26041, 26667, 27191, 28118, 29551, 31098], 54⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

theorem compactSamplesD7Chunk191_component0_pos : compactSamplesD7Chunk191.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk191_component0_neg : compactSamplesD7Chunk191.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk191_component0 : compactSamplesD7Chunk191.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk191_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk191_component0_neg)

theorem compactSamplesD7Chunk191_component1_pos : compactSamplesD7Chunk191.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk191_component1_neg : compactSamplesD7Chunk191.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk191_component1 : compactSamplesD7Chunk191.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk191_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk191_component1_neg)

theorem compactSamplesD7Chunk191_component2_pos : compactSamplesD7Chunk191.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk191_component2_neg : compactSamplesD7Chunk191.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk191_component2 : compactSamplesD7Chunk191.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk191_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk191_component2_neg)

theorem compactSamplesD7Chunk191_component3_pos : compactSamplesD7Chunk191.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk191_component3_neg : compactSamplesD7Chunk191.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk191_component3 : compactSamplesD7Chunk191.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk191_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk191_component3_neg)

theorem compactSamplesD7Chunk191_checked : compactSamplesD7Chunk191.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk191_component0 compactSamplesD7Chunk191_component1 compactSamplesD7Chunk191_component2 compactSamplesD7Chunk191_component3

def compactSamplesD7Chunk192 : List (CompactSampleData 7) := [
  ⟨⟨![19380, 19705, 20446, 20602, 21533, 22387, 23547], 41⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30795555544, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28869246202⟩⟩⟩]

theorem compactSamplesD7Chunk192_component0_pos : compactSamplesD7Chunk192.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk192_component0_neg : compactSamplesD7Chunk192.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk192_component0 : compactSamplesD7Chunk192.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk192_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk192_component0_neg)

theorem compactSamplesD7Chunk192_component1_pos : compactSamplesD7Chunk192.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk192_component1_neg : compactSamplesD7Chunk192.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk192_component1 : compactSamplesD7Chunk192.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk192_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk192_component1_neg)

theorem compactSamplesD7Chunk192_component2_pos : compactSamplesD7Chunk192.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk192_component2_neg : compactSamplesD7Chunk192.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk192_component2 : compactSamplesD7Chunk192.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk192_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk192_component2_neg)

theorem compactSamplesD7Chunk192_component3_pos : compactSamplesD7Chunk192.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk192_component3_neg : compactSamplesD7Chunk192.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk192_component3 : compactSamplesD7Chunk192.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk192_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk192_component3_neg)

theorem compactSamplesD7Chunk192_checked : compactSamplesD7Chunk192.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk192_component0 compactSamplesD7Chunk192_component1 compactSamplesD7Chunk192_component2 compactSamplesD7Chunk192_component3

end Goldbach.DS6.Finite
