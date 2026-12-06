import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk109 : List (CompactSampleData 7) := [
  ⟨⟨![5596, 5652, 5895, 6213, 6512, 6568, 6764], 12⟩, ⟨⟨34420000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34460000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk109_component0_pos : compactSamplesD7Chunk109.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk109_component0_neg : compactSamplesD7Chunk109.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk109_component0 : compactSamplesD7Chunk109.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk109_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk109_component0_neg)

theorem compactSamplesD7Chunk109_component1_pos : compactSamplesD7Chunk109.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk109_component1_neg : compactSamplesD7Chunk109.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk109_component1 : compactSamplesD7Chunk109.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk109_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk109_component1_neg)

theorem compactSamplesD7Chunk109_component2_pos : compactSamplesD7Chunk109.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk109_component2_neg : compactSamplesD7Chunk109.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk109_component2 : compactSamplesD7Chunk109.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk109_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk109_component2_neg)

theorem compactSamplesD7Chunk109_component3_pos : compactSamplesD7Chunk109.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk109_component3_neg : compactSamplesD7Chunk109.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk109_component3 : compactSamplesD7Chunk109.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk109_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk109_component3_neg)

theorem compactSamplesD7Chunk109_checked : compactSamplesD7Chunk109.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk109_component0 compactSamplesD7Chunk109_component1 compactSamplesD7Chunk109_component2 compactSamplesD7Chunk109_component3

def compactSamplesD7Chunk110 : List (CompactSampleData 7) := [
  ⟨⟨![15190, 15526, 15653, 15907, 17371, 17521, 18032], 32⟩, ⟨⟨34420000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34460000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk110_component0_pos : compactSamplesD7Chunk110.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk110_component0_neg : compactSamplesD7Chunk110.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk110_component0 : compactSamplesD7Chunk110.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk110_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk110_component0_neg)

theorem compactSamplesD7Chunk110_component1_pos : compactSamplesD7Chunk110.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk110_component1_neg : compactSamplesD7Chunk110.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk110_component1 : compactSamplesD7Chunk110.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk110_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk110_component1_neg)

theorem compactSamplesD7Chunk110_component2_pos : compactSamplesD7Chunk110.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk110_component2_neg : compactSamplesD7Chunk110.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk110_component2 : compactSamplesD7Chunk110.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk110_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk110_component2_neg)

theorem compactSamplesD7Chunk110_component3_pos : compactSamplesD7Chunk110.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk110_component3_neg : compactSamplesD7Chunk110.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk110_component3 : compactSamplesD7Chunk110.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk110_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk110_component3_neg)

theorem compactSamplesD7Chunk110_checked : compactSamplesD7Chunk110.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk110_component0 compactSamplesD7Chunk110_component1 compactSamplesD7Chunk110_component2 compactSamplesD7Chunk110_component3

end Goldbach.DS6.Finite
