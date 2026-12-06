import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk103 : List (CompactSampleData 7) := [
  ⟨⟨![9775, 9780, 9785, 10280, 10290, 10780, 11310], 20⟩, ⟨⟨34470000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34410000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk103_component0_pos : compactSamplesD7Chunk103.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk103_component0_neg : compactSamplesD7Chunk103.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk103_component0 : compactSamplesD7Chunk103.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk103_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk103_component0_neg)

theorem compactSamplesD7Chunk103_component1_pos : compactSamplesD7Chunk103.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk103_component1_neg : compactSamplesD7Chunk103.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk103_component1 : compactSamplesD7Chunk103.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk103_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk103_component1_neg)

theorem compactSamplesD7Chunk103_component2_pos : compactSamplesD7Chunk103.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk103_component2_neg : compactSamplesD7Chunk103.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk103_component2 : compactSamplesD7Chunk103.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk103_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk103_component2_neg)

theorem compactSamplesD7Chunk103_component3_pos : compactSamplesD7Chunk103.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk103_component3_neg : compactSamplesD7Chunk103.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk103_component3 : compactSamplesD7Chunk103.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk103_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk103_component3_neg)

theorem compactSamplesD7Chunk103_checked : compactSamplesD7Chunk103.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk103_component0 compactSamplesD7Chunk103_component1 compactSamplesD7Chunk103_component2 compactSamplesD7Chunk103_component3

def compactSamplesD7Chunk104 : List (CompactSampleData 7) := [
  ⟨⟨![13037, 13056, 13089, 14074, 14098, 14588, 15258], 27⟩, ⟨⟨34510000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34380000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

theorem compactSamplesD7Chunk104_component0_pos : compactSamplesD7Chunk104.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk104_component0_neg : compactSamplesD7Chunk104.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk104_component0 : compactSamplesD7Chunk104.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk104_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk104_component0_neg)

theorem compactSamplesD7Chunk104_component1_pos : compactSamplesD7Chunk104.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk104_component1_neg : compactSamplesD7Chunk104.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk104_component1 : compactSamplesD7Chunk104.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk104_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk104_component1_neg)

theorem compactSamplesD7Chunk104_component2_pos : compactSamplesD7Chunk104.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk104_component2_neg : compactSamplesD7Chunk104.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk104_component2 : compactSamplesD7Chunk104.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk104_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk104_component2_neg)

theorem compactSamplesD7Chunk104_component3_pos : compactSamplesD7Chunk104.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk104_component3_neg : compactSamplesD7Chunk104.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk104_component3 : compactSamplesD7Chunk104.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk104_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk104_component3_neg)

theorem compactSamplesD7Chunk104_checked : compactSamplesD7Chunk104.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk104_component0 compactSamplesD7Chunk104_component1 compactSamplesD7Chunk104_component2 compactSamplesD7Chunk104_component3

end Goldbach.DS6.Finite
