import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk223 : List (CompactSampleData 7) := [
  ⟨⟨![14229, 14347, 14619, 15082, 15244, 16228, 18251], 30⟩, ⟨⟨29650000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29630000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

theorem compactSamplesD7Chunk223_component0_pos : compactSamplesD7Chunk223.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk223_component0_neg : compactSamplesD7Chunk223.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk223_component0 : compactSamplesD7Chunk223.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk223_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk223_component0_neg)

theorem compactSamplesD7Chunk223_component1_pos : compactSamplesD7Chunk223.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk223_component1_neg : compactSamplesD7Chunk223.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk223_component1 : compactSamplesD7Chunk223.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk223_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk223_component1_neg)

theorem compactSamplesD7Chunk223_component2_pos : compactSamplesD7Chunk223.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk223_component2_neg : compactSamplesD7Chunk223.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk223_component2 : compactSamplesD7Chunk223.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk223_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk223_component2_neg)

theorem compactSamplesD7Chunk223_component3_pos : compactSamplesD7Chunk223.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk223_component3_neg : compactSamplesD7Chunk223.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk223_component3 : compactSamplesD7Chunk223.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk223_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk223_component3_neg)

theorem compactSamplesD7Chunk223_checked : compactSamplesD7Chunk223.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk223_component0 compactSamplesD7Chunk223_component1 compactSamplesD7Chunk223_component2 compactSamplesD7Chunk223_component3

def compactSamplesD7Chunk224 : List (CompactSampleData 7) := [
  ⟨⟨![15834, 15952, 16011, 16474, 16636, 17722, 20171], 33⟩, ⟨⟨29690000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

theorem compactSamplesD7Chunk224_component0_pos : compactSamplesD7Chunk224.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk224_component0_neg : compactSamplesD7Chunk224.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk224_component0 : compactSamplesD7Chunk224.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk224_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk224_component0_neg)

theorem compactSamplesD7Chunk224_component1_pos : compactSamplesD7Chunk224.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk224_component1_neg : compactSamplesD7Chunk224.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk224_component1 : compactSamplesD7Chunk224.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk224_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk224_component1_neg)

theorem compactSamplesD7Chunk224_component2_pos : compactSamplesD7Chunk224.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk224_component2_neg : compactSamplesD7Chunk224.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk224_component2 : compactSamplesD7Chunk224.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk224_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk224_component2_neg)

theorem compactSamplesD7Chunk224_component3_pos : compactSamplesD7Chunk224.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk224_component3_neg : compactSamplesD7Chunk224.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk224_component3 : compactSamplesD7Chunk224.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk224_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk224_component3_neg)

theorem compactSamplesD7Chunk224_checked : compactSamplesD7Chunk224.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk224_component0 compactSamplesD7Chunk224_component1 compactSamplesD7Chunk224_component2 compactSamplesD7Chunk224_component3

end Goldbach.DS6.Finite
