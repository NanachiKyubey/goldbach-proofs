import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk085 : List (CompactSampleData 7) := [
  ⟨⟨![13382, 13603, 13915, 14095, 14706, 15373, 15726], 28⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk085_component0_pos : compactSamplesD7Chunk085.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk085_component0_neg : compactSamplesD7Chunk085.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk085_component0 : compactSamplesD7Chunk085.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk085_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk085_component0_neg)

theorem compactSamplesD7Chunk085_component1_pos : compactSamplesD7Chunk085.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk085_component1_neg : compactSamplesD7Chunk085.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk085_component1 : compactSamplesD7Chunk085.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk085_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk085_component1_neg)

theorem compactSamplesD7Chunk085_component2_pos : compactSamplesD7Chunk085.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk085_component2_neg : compactSamplesD7Chunk085.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk085_component2 : compactSamplesD7Chunk085.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk085_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk085_component2_neg)

theorem compactSamplesD7Chunk085_component3_pos : compactSamplesD7Chunk085.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk085_component3_neg : compactSamplesD7Chunk085.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk085_component3 : compactSamplesD7Chunk085.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk085_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk085_component3_neg)

theorem compactSamplesD7Chunk085_checked : compactSamplesD7Chunk085.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk085_component0 compactSamplesD7Chunk085_component1 compactSamplesD7Chunk085_component2 compactSamplesD7Chunk085_component3

def compactSamplesD7Chunk086 : List (CompactSampleData 7) := [
  ⟨⟨![16419, 16598, 16946, 17255, 17589, 18411, 19182], 34⟩, ⟨⟨34350000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34500000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk086_component0_pos : compactSamplesD7Chunk086.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk086_component0_neg : compactSamplesD7Chunk086.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk086_component0 : compactSamplesD7Chunk086.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk086_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk086_component0_neg)

theorem compactSamplesD7Chunk086_component1_pos : compactSamplesD7Chunk086.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk086_component1_neg : compactSamplesD7Chunk086.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk086_component1 : compactSamplesD7Chunk086.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk086_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk086_component1_neg)

theorem compactSamplesD7Chunk086_component2_pos : compactSamplesD7Chunk086.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk086_component2_neg : compactSamplesD7Chunk086.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk086_component2 : compactSamplesD7Chunk086.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk086_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk086_component2_neg)

theorem compactSamplesD7Chunk086_component3_pos : compactSamplesD7Chunk086.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk086_component3_neg : compactSamplesD7Chunk086.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk086_component3 : compactSamplesD7Chunk086.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk086_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk086_component3_neg)

theorem compactSamplesD7Chunk086_checked : compactSamplesD7Chunk086.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk086_component0 compactSamplesD7Chunk086_component1 compactSamplesD7Chunk086_component2 compactSamplesD7Chunk086_component3

end Goldbach.DS6.Finite
