import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk063 : List (CompactSampleData 7) := [
  ⟨⟨![14402, 14776, 14829, 14935, 16132, 16226, 16700], 30⟩, ⟨⟨34520000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34360000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk063_component0_pos : compactSamplesD7Chunk063.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk063_component0_neg : compactSamplesD7Chunk063.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk063_component0 : compactSamplesD7Chunk063.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk063_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk063_component0_neg)

theorem compactSamplesD7Chunk063_component1_pos : compactSamplesD7Chunk063.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk063_component1_neg : compactSamplesD7Chunk063.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk063_component1 : compactSamplesD7Chunk063.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk063_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk063_component1_neg)

theorem compactSamplesD7Chunk063_component2_pos : compactSamplesD7Chunk063.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk063_component2_neg : compactSamplesD7Chunk063.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk063_component2 : compactSamplesD7Chunk063.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk063_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk063_component2_neg)

theorem compactSamplesD7Chunk063_component3_pos : compactSamplesD7Chunk063.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk063_component3_neg : compactSamplesD7Chunk063.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk063_component3 : compactSamplesD7Chunk063.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk063_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk063_component3_neg)

theorem compactSamplesD7Chunk063_checked : compactSamplesD7Chunk063.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk063_component0 compactSamplesD7Chunk063_component1 compactSamplesD7Chunk063_component2 compactSamplesD7Chunk063_component3

def compactSamplesD7Chunk064 : List (CompactSampleData 7) := [
  ⟨⟨![16574, 16701, 16818, 17494, 17626, 18009, 19178], 34⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk064_component0_pos : compactSamplesD7Chunk064.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk064_component0_neg : compactSamplesD7Chunk064.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk064_component0 : compactSamplesD7Chunk064.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk064_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk064_component0_neg)

theorem compactSamplesD7Chunk064_component1_pos : compactSamplesD7Chunk064.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk064_component1_neg : compactSamplesD7Chunk064.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk064_component1 : compactSamplesD7Chunk064.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk064_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk064_component1_neg)

theorem compactSamplesD7Chunk064_component2_pos : compactSamplesD7Chunk064.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk064_component2_neg : compactSamplesD7Chunk064.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk064_component2 : compactSamplesD7Chunk064.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk064_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk064_component2_neg)

theorem compactSamplesD7Chunk064_component3_pos : compactSamplesD7Chunk064.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk064_component3_neg : compactSamplesD7Chunk064.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk064_component3 : compactSamplesD7Chunk064.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk064_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk064_component3_neg)

theorem compactSamplesD7Chunk064_checked : compactSamplesD7Chunk064.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk064_component0 compactSamplesD7Chunk064_component1 compactSamplesD7Chunk064_component2 compactSamplesD7Chunk064_component3

end Goldbach.DS6.Finite
