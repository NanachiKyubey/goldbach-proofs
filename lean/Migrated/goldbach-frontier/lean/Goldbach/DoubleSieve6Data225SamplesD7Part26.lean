import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk051 : List (CompactSampleData 7) := [
  ⟨⟨![19202, 19447, 19971, 20480, 20934, 21458, 22508], 40⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk051_component0_pos : compactSamplesD7Chunk051.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk051_component0_neg : compactSamplesD7Chunk051.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk051_component0 : compactSamplesD7Chunk051.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk051_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk051_component0_neg)

theorem compactSamplesD7Chunk051_component1_pos : compactSamplesD7Chunk051.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk051_component1_neg : compactSamplesD7Chunk051.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk051_component1 : compactSamplesD7Chunk051.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk051_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk051_component1_neg)

theorem compactSamplesD7Chunk051_component2_pos : compactSamplesD7Chunk051.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk051_component2_neg : compactSamplesD7Chunk051.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk051_component2 : compactSamplesD7Chunk051.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk051_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk051_component2_neg)

theorem compactSamplesD7Chunk051_component3_pos : compactSamplesD7Chunk051.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk051_component3_neg : compactSamplesD7Chunk051.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk051_component3 : compactSamplesD7Chunk051.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk051_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk051_component3_neg)

theorem compactSamplesD7Chunk051_checked : compactSamplesD7Chunk051.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk051_component0 compactSamplesD7Chunk051_component1 compactSamplesD7Chunk051_component2 compactSamplesD7Chunk051_component3

def compactSamplesD7Chunk052 : List (CompactSampleData 7) := [
  ⟨⟨![12813, 13048, 13587, 13739, 14259, 14566, 15188], 27⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk052_component0_pos : compactSamplesD7Chunk052.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk052_component0_neg : compactSamplesD7Chunk052.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk052_component0 : compactSamplesD7Chunk052.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk052_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk052_component0_neg)

theorem compactSamplesD7Chunk052_component1_pos : compactSamplesD7Chunk052.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk052_component1_neg : compactSamplesD7Chunk052.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk052_component1 : compactSamplesD7Chunk052.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk052_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk052_component1_neg)

theorem compactSamplesD7Chunk052_component2_pos : compactSamplesD7Chunk052.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk052_component2_neg : compactSamplesD7Chunk052.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk052_component2 : compactSamplesD7Chunk052.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk052_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk052_component2_neg)

theorem compactSamplesD7Chunk052_component3_pos : compactSamplesD7Chunk052.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk052_component3_neg : compactSamplesD7Chunk052.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk052_component3 : compactSamplesD7Chunk052.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk052_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk052_component3_neg)

theorem compactSamplesD7Chunk052_checked : compactSamplesD7Chunk052.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk052_component0 compactSamplesD7Chunk052_component1 compactSamplesD7Chunk052_component2 compactSamplesD7Chunk052_component3

end Goldbach.DS6.Finite
