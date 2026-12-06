import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk055 : List (CompactSampleData 7) := [
  ⟨⟨![13905, 14173, 14318, 15040, 15134, 15496, 16334], 29⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk055_component0_pos : compactSamplesD7Chunk055.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk055_component0_neg : compactSamplesD7Chunk055.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk055_component0 : compactSamplesD7Chunk055.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk055_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk055_component0_neg)

theorem compactSamplesD7Chunk055_component1_pos : compactSamplesD7Chunk055.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk055_component1_neg : compactSamplesD7Chunk055.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk055_component1 : compactSamplesD7Chunk055.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk055_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk055_component1_neg)

theorem compactSamplesD7Chunk055_component2_pos : compactSamplesD7Chunk055.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk055_component2_neg : compactSamplesD7Chunk055.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk055_component2 : compactSamplesD7Chunk055.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk055_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk055_component2_neg)

theorem compactSamplesD7Chunk055_component3_pos : compactSamplesD7Chunk055.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk055_component3_neg : compactSamplesD7Chunk055.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk055_component3 : compactSamplesD7Chunk055.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk055_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk055_component3_neg)

theorem compactSamplesD7Chunk055_checked : compactSamplesD7Chunk055.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk055_component0 compactSamplesD7Chunk055_component1 compactSamplesD7Chunk055_component2 compactSamplesD7Chunk055_component3

def compactSamplesD7Chunk056 : List (CompactSampleData 7) := [
  ⟨⟨![5762, 6012, 6068, 6096, 6152, 6346, 6764], 12⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk056_component0_pos : compactSamplesD7Chunk056.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk056_component0_neg : compactSamplesD7Chunk056.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk056_component0 : compactSamplesD7Chunk056.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk056_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk056_component0_neg)

theorem compactSamplesD7Chunk056_component1_pos : compactSamplesD7Chunk056.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk056_component1_neg : compactSamplesD7Chunk056.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk056_component1 : compactSamplesD7Chunk056.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk056_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk056_component1_neg)

theorem compactSamplesD7Chunk056_component2_pos : compactSamplesD7Chunk056.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk056_component2_neg : compactSamplesD7Chunk056.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk056_component2 : compactSamplesD7Chunk056.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk056_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk056_component2_neg)

theorem compactSamplesD7Chunk056_component3_pos : compactSamplesD7Chunk056.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk056_component3_neg : compactSamplesD7Chunk056.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk056_component3 : compactSamplesD7Chunk056.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk056_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk056_component3_neg)

theorem compactSamplesD7Chunk056_checked : compactSamplesD7Chunk056.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk056_component0 compactSamplesD7Chunk056_component1 compactSamplesD7Chunk056_component2 compactSamplesD7Chunk056_component3

end Goldbach.DS6.Finite
