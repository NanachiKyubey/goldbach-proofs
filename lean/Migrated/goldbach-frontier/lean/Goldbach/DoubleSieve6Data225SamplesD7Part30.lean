import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk059 : List (CompactSampleData 7) := [
  ⟨⟨![22167, 22494, 22879, 23003, 24507, 24804, 25746], 46⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk059_component0_pos : compactSamplesD7Chunk059.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk059_component0_neg : compactSamplesD7Chunk059.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk059_component0 : compactSamplesD7Chunk059.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk059_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk059_component0_neg)

theorem compactSamplesD7Chunk059_component1_pos : compactSamplesD7Chunk059.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk059_component1_neg : compactSamplesD7Chunk059.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk059_component1 : compactSamplesD7Chunk059.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk059_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk059_component1_neg)

theorem compactSamplesD7Chunk059_component2_pos : compactSamplesD7Chunk059.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk059_component2_neg : compactSamplesD7Chunk059.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk059_component2 : compactSamplesD7Chunk059.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk059_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk059_component2_neg)

theorem compactSamplesD7Chunk059_component3_pos : compactSamplesD7Chunk059.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk059_component3_neg : compactSamplesD7Chunk059.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk059_component3 : compactSamplesD7Chunk059.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk059_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk059_component3_neg)

theorem compactSamplesD7Chunk059_checked : compactSamplesD7Chunk059.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk059_component0 compactSamplesD7Chunk059_component1 compactSamplesD7Chunk059_component2 compactSamplesD7Chunk059_component3

def compactSamplesD7Chunk060 : List (CompactSampleData 7) := [
  ⟨⟨![24734, 24875, 25454, 25977, 26599, 27213, 28748], 51⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk060_component0_pos : compactSamplesD7Chunk060.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk060_component0_neg : compactSamplesD7Chunk060.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk060_component0 : compactSamplesD7Chunk060.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk060_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk060_component0_neg)

theorem compactSamplesD7Chunk060_component1_pos : compactSamplesD7Chunk060.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk060_component1_neg : compactSamplesD7Chunk060.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk060_component1 : compactSamplesD7Chunk060.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk060_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk060_component1_neg)

theorem compactSamplesD7Chunk060_component2_pos : compactSamplesD7Chunk060.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk060_component2_neg : compactSamplesD7Chunk060.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk060_component2 : compactSamplesD7Chunk060.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk060_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk060_component2_neg)

theorem compactSamplesD7Chunk060_component3_pos : compactSamplesD7Chunk060.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk060_component3_neg : compactSamplesD7Chunk060.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk060_component3 : compactSamplesD7Chunk060.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk060_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk060_component3_neg)

theorem compactSamplesD7Chunk060_checked : compactSamplesD7Chunk060.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk060_component0 compactSamplesD7Chunk060_component1 compactSamplesD7Chunk060_component2 compactSamplesD7Chunk060_component3

end Goldbach.DS6.Finite
