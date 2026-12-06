import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk075 : List (CompactSampleData 7) := [
  ⟨⟨![14089, 14170, 14229, 14722, 14884, 16028, 16278], 29⟩, ⟨⟨34270000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34560000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

theorem compactSamplesD7Chunk075_component0_pos : compactSamplesD7Chunk075.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk075_component0_neg : compactSamplesD7Chunk075.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk075_component0 : compactSamplesD7Chunk075.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk075_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk075_component0_neg)

theorem compactSamplesD7Chunk075_component1_pos : compactSamplesD7Chunk075.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk075_component1_neg : compactSamplesD7Chunk075.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk075_component1 : compactSamplesD7Chunk075.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk075_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk075_component1_neg)

theorem compactSamplesD7Chunk075_component2_pos : compactSamplesD7Chunk075.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk075_component2_neg : compactSamplesD7Chunk075.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk075_component2 : compactSamplesD7Chunk075.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk075_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk075_component2_neg)

theorem compactSamplesD7Chunk075_component3_pos : compactSamplesD7Chunk075.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk075_component3_neg : compactSamplesD7Chunk075.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk075_component3 : compactSamplesD7Chunk075.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk075_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk075_component3_neg)

theorem compactSamplesD7Chunk075_checked : compactSamplesD7Chunk075.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk075_component0 compactSamplesD7Chunk075_component1 compactSamplesD7Chunk075_component2 compactSamplesD7Chunk075_component3

def compactSamplesD7Chunk076 : List (CompactSampleData 7) := [
  ⟨⟨![18499, 18589, 18879, 19147, 19537, 20759, 21390], 38⟩, ⟨⟨34270000000, 34440000000⟩, ⟨35626666648, 36057777658⟩, ⟨34720000000, 34560000000⟩, ⟨34720000000, 33693333534⟩⟩⟩]

theorem compactSamplesD7Chunk076_component0_pos : compactSamplesD7Chunk076.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk076_component0_neg : compactSamplesD7Chunk076.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk076_component0 : compactSamplesD7Chunk076.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk076_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk076_component0_neg)

theorem compactSamplesD7Chunk076_component1_pos : compactSamplesD7Chunk076.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk076_component1_neg : compactSamplesD7Chunk076.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk076_component1 : compactSamplesD7Chunk076.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk076_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk076_component1_neg)

theorem compactSamplesD7Chunk076_component2_pos : compactSamplesD7Chunk076.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk076_component2_neg : compactSamplesD7Chunk076.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk076_component2 : compactSamplesD7Chunk076.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk076_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk076_component2_neg)

theorem compactSamplesD7Chunk076_component3_pos : compactSamplesD7Chunk076.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk076_component3_neg : compactSamplesD7Chunk076.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk076_component3 : compactSamplesD7Chunk076.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk076_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk076_component3_neg)

theorem compactSamplesD7Chunk076_checked : compactSamplesD7Chunk076.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk076_component0 compactSamplesD7Chunk076_component1 compactSamplesD7Chunk076_component2 compactSamplesD7Chunk076_component3

end Goldbach.DS6.Finite
