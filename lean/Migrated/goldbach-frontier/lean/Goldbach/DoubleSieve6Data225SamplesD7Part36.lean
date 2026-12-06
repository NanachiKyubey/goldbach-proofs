import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk071 : List (CompactSampleData 7) := [
  ⟨⟨![4495, 4509, 4544, 4572, 4586, 4614, 5080], 9⟩, ⟨⟨34600000000, 34440000000⟩, ⟨35906666648, 36057777658⟩, ⟨34720000000, 34300000000⟩, ⟨34720000000, 33662222426⟩⟩⟩]

theorem compactSamplesD7Chunk071_component0_pos : compactSamplesD7Chunk071.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk071_component0_neg : compactSamplesD7Chunk071.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk071_component0 : compactSamplesD7Chunk071.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk071_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk071_component0_neg)

theorem compactSamplesD7Chunk071_component1_pos : compactSamplesD7Chunk071.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk071_component1_neg : compactSamplesD7Chunk071.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk071_component1 : compactSamplesD7Chunk071.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk071_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk071_component1_neg)

theorem compactSamplesD7Chunk071_component2_pos : compactSamplesD7Chunk071.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk071_component2_neg : compactSamplesD7Chunk071.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk071_component2 : compactSamplesD7Chunk071.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk071_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk071_component2_neg)

theorem compactSamplesD7Chunk071_component3_pos : compactSamplesD7Chunk071.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk071_component3_neg : compactSamplesD7Chunk071.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk071_component3 : compactSamplesD7Chunk071.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk071_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk071_component3_neg)

theorem compactSamplesD7Chunk071_checked : compactSamplesD7Chunk071.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk071_component0 compactSamplesD7Chunk071_component1 compactSamplesD7Chunk071_component2 compactSamplesD7Chunk071_component3

def compactSamplesD7Chunk072 : List (CompactSampleData 7) := [
  ⟨⟨![5525, 5539, 5546, 5574, 5588, 5616, 6212], 11⟩, ⟨⟨34640000000, 34440000000⟩, ⟨35946666648, 36057777658⟩, ⟨34720000000, 34270000000⟩, ⟨34720000000, 33657777982⟩⟩⟩]

theorem compactSamplesD7Chunk072_component0_pos : compactSamplesD7Chunk072.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk072_component0_neg : compactSamplesD7Chunk072.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk072_component0 : compactSamplesD7Chunk072.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk072_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk072_component0_neg)

theorem compactSamplesD7Chunk072_component1_pos : compactSamplesD7Chunk072.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk072_component1_neg : compactSamplesD7Chunk072.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk072_component1 : compactSamplesD7Chunk072.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk072_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk072_component1_neg)

theorem compactSamplesD7Chunk072_component2_pos : compactSamplesD7Chunk072.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk072_component2_neg : compactSamplesD7Chunk072.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk072_component2 : compactSamplesD7Chunk072.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk072_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk072_component2_neg)

theorem compactSamplesD7Chunk072_component3_pos : compactSamplesD7Chunk072.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk072_component3_neg : compactSamplesD7Chunk072.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk072_component3 : compactSamplesD7Chunk072.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk072_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk072_component3_neg)

theorem compactSamplesD7Chunk072_checked : compactSamplesD7Chunk072.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk072_component0 compactSamplesD7Chunk072_component1 compactSamplesD7Chunk072_component2 compactSamplesD7Chunk072_component3

end Goldbach.DS6.Finite
