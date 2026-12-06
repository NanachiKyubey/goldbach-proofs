import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk011 : List (CompactSampleData 7) := [
  ⟨⟨![10206, 10382, 10712, 10800, 11042, 11218, 11240], 21⟩, ⟨⟨34320000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34510000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

theorem compactSamplesD7Chunk011_component0_pos : compactSamplesD7Chunk011.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk011_component0_neg : compactSamplesD7Chunk011.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk011_component0 : compactSamplesD7Chunk011.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk011_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk011_component0_neg)

theorem compactSamplesD7Chunk011_component1_pos : compactSamplesD7Chunk011.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk011_component1_neg : compactSamplesD7Chunk011.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk011_component1 : compactSamplesD7Chunk011.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk011_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk011_component1_neg)

theorem compactSamplesD7Chunk011_component2_pos : compactSamplesD7Chunk011.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk011_component2_neg : compactSamplesD7Chunk011.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk011_component2 : compactSamplesD7Chunk011.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk011_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk011_component2_neg)

theorem compactSamplesD7Chunk011_component3_pos : compactSamplesD7Chunk011.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk011_component3_neg : compactSamplesD7Chunk011.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk011_component3 : compactSamplesD7Chunk011.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk011_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk011_component3_neg)

theorem compactSamplesD7Chunk011_checked : compactSamplesD7Chunk011.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk011_component0 compactSamplesD7Chunk011_component1 compactSamplesD7Chunk011_component2 compactSamplesD7Chunk011_component3

def compactSamplesD7Chunk012 : List (CompactSampleData 7) := [
  ⟨⟨![16819, 17041, 18033, 18167, 18212, 18434, 19294], 35⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

theorem compactSamplesD7Chunk012_component0_pos : compactSamplesD7Chunk012.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk012_component0_neg : compactSamplesD7Chunk012.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk012_component0 : compactSamplesD7Chunk012.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk012_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk012_component0_neg)

theorem compactSamplesD7Chunk012_component1_pos : compactSamplesD7Chunk012.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk012_component1_neg : compactSamplesD7Chunk012.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk012_component1 : compactSamplesD7Chunk012.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk012_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk012_component1_neg)

theorem compactSamplesD7Chunk012_component2_pos : compactSamplesD7Chunk012.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk012_component2_neg : compactSamplesD7Chunk012.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk012_component2 : compactSamplesD7Chunk012.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk012_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk012_component2_neg)

theorem compactSamplesD7Chunk012_component3_pos : compactSamplesD7Chunk012.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk012_component3_neg : compactSamplesD7Chunk012.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk012_component3 : compactSamplesD7Chunk012.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk012_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk012_component3_neg)

theorem compactSamplesD7Chunk012_checked : compactSamplesD7Chunk012.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk012_component0 compactSamplesD7Chunk012_component1 compactSamplesD7Chunk012_component2 compactSamplesD7Chunk012_component3

end Goldbach.DS6.Finite
