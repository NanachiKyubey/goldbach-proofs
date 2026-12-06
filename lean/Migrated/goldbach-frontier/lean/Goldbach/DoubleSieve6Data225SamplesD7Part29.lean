import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk057 : List (CompactSampleData 7) := [
  ⟨⟨![34053, 34390, 34694, 35158, 36870, 37543, 39292], 70⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk057_component0_pos : compactSamplesD7Chunk057.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk057_component0_neg : compactSamplesD7Chunk057.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk057_component0 : compactSamplesD7Chunk057.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk057_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk057_component0_neg)

theorem compactSamplesD7Chunk057_component1_pos : compactSamplesD7Chunk057.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk057_component1_neg : compactSamplesD7Chunk057.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk057_component1 : compactSamplesD7Chunk057.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk057_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk057_component1_neg)

theorem compactSamplesD7Chunk057_component2_pos : compactSamplesD7Chunk057.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk057_component2_neg : compactSamplesD7Chunk057.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk057_component2 : compactSamplesD7Chunk057.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk057_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk057_component2_neg)

theorem compactSamplesD7Chunk057_component3_pos : compactSamplesD7Chunk057.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk057_component3_neg : compactSamplesD7Chunk057.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk057_component3 : compactSamplesD7Chunk057.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk057_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk057_component3_neg)

theorem compactSamplesD7Chunk057_checked : compactSamplesD7Chunk057.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk057_component0 compactSamplesD7Chunk057_component1 compactSamplesD7Chunk057_component2 compactSamplesD7Chunk057_component3

def compactSamplesD7Chunk058 : List (CompactSampleData 7) := [
  ⟨⟨![31493, 31830, 32139, 32755, 34383, 34938, 36462], 65⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk058_component0_pos : compactSamplesD7Chunk058.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk058_component0_neg : compactSamplesD7Chunk058.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk058_component0 : compactSamplesD7Chunk058.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk058_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk058_component0_neg)

theorem compactSamplesD7Chunk058_component1_pos : compactSamplesD7Chunk058.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk058_component1_neg : compactSamplesD7Chunk058.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk058_component1 : compactSamplesD7Chunk058.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk058_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk058_component1_neg)

theorem compactSamplesD7Chunk058_component2_pos : compactSamplesD7Chunk058.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk058_component2_neg : compactSamplesD7Chunk058.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk058_component2 : compactSamplesD7Chunk058.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk058_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk058_component2_neg)

theorem compactSamplesD7Chunk058_component3_pos : compactSamplesD7Chunk058.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk058_component3_neg : compactSamplesD7Chunk058.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk058_component3 : compactSamplesD7Chunk058.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk058_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk058_component3_neg)

theorem compactSamplesD7Chunk058_checked : compactSamplesD7Chunk058.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk058_component0 compactSamplesD7Chunk058_component1 compactSamplesD7Chunk058_component2 compactSamplesD7Chunk058_component3

end Goldbach.DS6.Finite
