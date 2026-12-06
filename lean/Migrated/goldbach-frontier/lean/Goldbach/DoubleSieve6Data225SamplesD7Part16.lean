import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk031 : List (CompactSampleData 7) := [
  ⟨⟨![12258, 12770, 13150, 13442, 13701, 13777, 14502], 26⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk031_component0_pos : compactSamplesD7Chunk031.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk031_component0_neg : compactSamplesD7Chunk031.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk031_component0 : compactSamplesD7Chunk031.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk031_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk031_component0_neg)

theorem compactSamplesD7Chunk031_component1_pos : compactSamplesD7Chunk031.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk031_component1_neg : compactSamplesD7Chunk031.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk031_component1 : compactSamplesD7Chunk031.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk031_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk031_component1_neg)

theorem compactSamplesD7Chunk031_component2_pos : compactSamplesD7Chunk031.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk031_component2_neg : compactSamplesD7Chunk031.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk031_component2 : compactSamplesD7Chunk031.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk031_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk031_component2_neg)

theorem compactSamplesD7Chunk031_component3_pos : compactSamplesD7Chunk031.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk031_component3_neg : compactSamplesD7Chunk031.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk031_component3 : compactSamplesD7Chunk031.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk031_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk031_component3_neg)

theorem compactSamplesD7Chunk031_checked : compactSamplesD7Chunk031.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk031_component0 compactSamplesD7Chunk031_component1 compactSamplesD7Chunk031_component2 compactSamplesD7Chunk031_component3

def compactSamplesD7Chunk032 : List (CompactSampleData 7) := [
  ⟨⟨![10262, 10774, 11174, 11326, 11661, 11737, 12266], 22⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk032_component0_pos : compactSamplesD7Chunk032.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk032_component0_neg : compactSamplesD7Chunk032.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk032_component0 : compactSamplesD7Chunk032.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk032_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk032_component0_neg)

theorem compactSamplesD7Chunk032_component1_pos : compactSamplesD7Chunk032.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk032_component1_neg : compactSamplesD7Chunk032.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk032_component1 : compactSamplesD7Chunk032.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk032_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk032_component1_neg)

theorem compactSamplesD7Chunk032_component2_pos : compactSamplesD7Chunk032.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk032_component2_neg : compactSamplesD7Chunk032.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk032_component2 : compactSamplesD7Chunk032.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk032_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk032_component2_neg)

theorem compactSamplesD7Chunk032_component3_pos : compactSamplesD7Chunk032.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk032_component3_neg : compactSamplesD7Chunk032.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk032_component3 : compactSamplesD7Chunk032.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk032_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk032_component3_neg)

theorem compactSamplesD7Chunk032_checked : compactSamplesD7Chunk032.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk032_component0 compactSamplesD7Chunk032_component1 compactSamplesD7Chunk032_component2 compactSamplesD7Chunk032_component3

end Goldbach.DS6.Finite
