import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk067 : List (CompactSampleData 7) := [
  ⟨⟨![10206, 10294, 10338, 10426, 11328, 11416, 11592], 21⟩, ⟨⟨34560000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34330000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

theorem compactSamplesD7Chunk067_component0_pos : compactSamplesD7Chunk067.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk067_component0_neg : compactSamplesD7Chunk067.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk067_component0 : compactSamplesD7Chunk067.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk067_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk067_component0_neg)

theorem compactSamplesD7Chunk067_component1_pos : compactSamplesD7Chunk067.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk067_component1_neg : compactSamplesD7Chunk067.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk067_component1 : compactSamplesD7Chunk067.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk067_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk067_component1_neg)

theorem compactSamplesD7Chunk067_component2_pos : compactSamplesD7Chunk067.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk067_component2_neg : compactSamplesD7Chunk067.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk067_component2 : compactSamplesD7Chunk067.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk067_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk067_component2_neg)

theorem compactSamplesD7Chunk067_component3_pos : compactSamplesD7Chunk067.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk067_component3_neg : compactSamplesD7Chunk067.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk067_component3 : compactSamplesD7Chunk067.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk067_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk067_component3_neg)

theorem compactSamplesD7Chunk067_checked : compactSamplesD7Chunk067.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk067_component0 compactSamplesD7Chunk067_component1 compactSamplesD7Chunk067_component2 compactSamplesD7Chunk067_component3

def compactSamplesD7Chunk068 : List (CompactSampleData 7) := [
  ⟨⟨![19584, 19645, 19762, 20623, 20689, 21123, 22574], 40⟩, ⟨⟨34520000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34360000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk068_component0_pos : compactSamplesD7Chunk068.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk068_component0_neg : compactSamplesD7Chunk068.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk068_component0 : compactSamplesD7Chunk068.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk068_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk068_component0_neg)

theorem compactSamplesD7Chunk068_component1_pos : compactSamplesD7Chunk068.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk068_component1_neg : compactSamplesD7Chunk068.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk068_component1 : compactSamplesD7Chunk068.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk068_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk068_component1_neg)

theorem compactSamplesD7Chunk068_component2_pos : compactSamplesD7Chunk068.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk068_component2_neg : compactSamplesD7Chunk068.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk068_component2 : compactSamplesD7Chunk068.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk068_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk068_component2_neg)

theorem compactSamplesD7Chunk068_component3_pos : compactSamplesD7Chunk068.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk068_component3_neg : compactSamplesD7Chunk068.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk068_component3 : compactSamplesD7Chunk068.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk068_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk068_component3_neg)

theorem compactSamplesD7Chunk068_checked : compactSamplesD7Chunk068.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk068_component0 compactSamplesD7Chunk068_component1 compactSamplesD7Chunk068_component2 compactSamplesD7Chunk068_component3

end Goldbach.DS6.Finite
