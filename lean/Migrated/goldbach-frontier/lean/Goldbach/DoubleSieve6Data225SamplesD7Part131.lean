import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk261 : List (CompactSampleData 7) := [
  ⟨⟨![7108, 7145, 7182, 7478, 7552, 8564, 8971], 15⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24640000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

theorem compactSamplesD7Chunk261_component0_pos : compactSamplesD7Chunk261.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk261_component0_neg : compactSamplesD7Chunk261.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk261_component0 : compactSamplesD7Chunk261.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk261_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk261_component0_neg)

theorem compactSamplesD7Chunk261_component1_pos : compactSamplesD7Chunk261.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk261_component1_neg : compactSamplesD7Chunk261.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk261_component1 : compactSamplesD7Chunk261.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk261_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk261_component1_neg)

theorem compactSamplesD7Chunk261_component2_pos : compactSamplesD7Chunk261.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk261_component2_neg : compactSamplesD7Chunk261.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk261_component2 : compactSamplesD7Chunk261.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk261_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk261_component2_neg)

theorem compactSamplesD7Chunk261_component3_pos : compactSamplesD7Chunk261.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk261_component3_neg : compactSamplesD7Chunk261.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk261_component3 : compactSamplesD7Chunk261.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk261_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk261_component3_neg)

theorem compactSamplesD7Chunk261_checked : compactSamplesD7Chunk261.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk261_component0 compactSamplesD7Chunk261_component1 compactSamplesD7Chunk261_component2 compactSamplesD7Chunk261_component3

def compactSamplesD7Chunk262 : List (CompactSampleData 7) := [
  ⟨⟨![8073, 8184, 8221, 8332, 8369, 9696, 10325], 17⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24640000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

theorem compactSamplesD7Chunk262_component0_pos : compactSamplesD7Chunk262.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk262_component0_neg : compactSamplesD7Chunk262.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk262_component0 : compactSamplesD7Chunk262.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk262_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk262_component0_neg)

theorem compactSamplesD7Chunk262_component1_pos : compactSamplesD7Chunk262.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk262_component1_neg : compactSamplesD7Chunk262.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk262_component1 : compactSamplesD7Chunk262.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk262_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk262_component1_neg)

theorem compactSamplesD7Chunk262_component2_pos : compactSamplesD7Chunk262.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk262_component2_neg : compactSamplesD7Chunk262.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk262_component2 : compactSamplesD7Chunk262.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk262_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk262_component2_neg)

theorem compactSamplesD7Chunk262_component3_pos : compactSamplesD7Chunk262.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk262_component3_neg : compactSamplesD7Chunk262.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk262_component3 : compactSamplesD7Chunk262.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk262_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk262_component3_neg)

theorem compactSamplesD7Chunk262_checked : compactSamplesD7Chunk262.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk262_component0 compactSamplesD7Chunk262_component1 compactSamplesD7Chunk262_component2 compactSamplesD7Chunk262_component3

end Goldbach.DS6.Finite
