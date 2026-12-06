import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk007 : List (CompactSampleData 7) := [
  ⟨⟨![13276, 13452, 13716, 13892, 14068, 14332, 14464], 27⟩, ⟨⟨34200000000, 34440000000⟩, ⟨35506666648, 36057777658⟩, ⟨34720000000, 34600000000⟩, ⟨34720000000, 33706666866⟩⟩⟩]

theorem compactSamplesD7Chunk007_component0_pos : compactSamplesD7Chunk007.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk007_component0_neg : compactSamplesD7Chunk007.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk007_component0 : compactSamplesD7Chunk007.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk007_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk007_component0_neg)

theorem compactSamplesD7Chunk007_component1_pos : compactSamplesD7Chunk007.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk007_component1_neg : compactSamplesD7Chunk007.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk007_component1 : compactSamplesD7Chunk007.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk007_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk007_component1_neg)

theorem compactSamplesD7Chunk007_component2_pos : compactSamplesD7Chunk007.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk007_component2_neg : compactSamplesD7Chunk007.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk007_component2 : compactSamplesD7Chunk007.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk007_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk007_component2_neg)

theorem compactSamplesD7Chunk007_component3_pos : compactSamplesD7Chunk007.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk007_component3_neg : compactSamplesD7Chunk007.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk007_component3 : compactSamplesD7Chunk007.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk007_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk007_component3_neg)

theorem compactSamplesD7Chunk007_checked : compactSamplesD7Chunk007.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk007_component0 compactSamplesD7Chunk007_component1 compactSamplesD7Chunk007_component2 compactSamplesD7Chunk007_component3

def compactSamplesD7Chunk008 : List (CompactSampleData 7) := [
  ⟨⟨![13232, 13408, 13672, 13936, 14112, 14376, 14464], 27⟩, ⟨⟨34240000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34570000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

theorem compactSamplesD7Chunk008_component0_pos : compactSamplesD7Chunk008.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk008_component0_neg : compactSamplesD7Chunk008.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk008_component0 : compactSamplesD7Chunk008.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk008_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk008_component0_neg)

theorem compactSamplesD7Chunk008_component1_pos : compactSamplesD7Chunk008.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk008_component1_neg : compactSamplesD7Chunk008.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk008_component1 : compactSamplesD7Chunk008.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk008_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk008_component1_neg)

theorem compactSamplesD7Chunk008_component2_pos : compactSamplesD7Chunk008.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk008_component2_neg : compactSamplesD7Chunk008.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk008_component2 : compactSamplesD7Chunk008.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk008_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk008_component2_neg)

theorem compactSamplesD7Chunk008_component3_pos : compactSamplesD7Chunk008.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk008_component3_neg : compactSamplesD7Chunk008.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk008_component3 : compactSamplesD7Chunk008.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk008_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk008_component3_neg)

theorem compactSamplesD7Chunk008_checked : compactSamplesD7Chunk008.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk008_component0 compactSamplesD7Chunk008_component1 compactSamplesD7Chunk008_component2 compactSamplesD7Chunk008_component3

end Goldbach.DS6.Finite
