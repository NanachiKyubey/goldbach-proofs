import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk099 : List (CompactSampleData 7) := [
  ⟨⟨![14820, 15110, 15200, 15380, 16632, 17034, 17424], 31⟩, ⟨⟨34470000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34410000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk099_component0_pos : compactSamplesD7Chunk099.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk099_component0_neg : compactSamplesD7Chunk099.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk099_component0 : compactSamplesD7Chunk099.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk099_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk099_component0_neg)

theorem compactSamplesD7Chunk099_component1_pos : compactSamplesD7Chunk099.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk099_component1_neg : compactSamplesD7Chunk099.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk099_component1 : compactSamplesD7Chunk099.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk099_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk099_component1_neg)

theorem compactSamplesD7Chunk099_component2_pos : compactSamplesD7Chunk099.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk099_component2_neg : compactSamplesD7Chunk099.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk099_component2 : compactSamplesD7Chunk099.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk099_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk099_component2_neg)

theorem compactSamplesD7Chunk099_component3_pos : compactSamplesD7Chunk099.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk099_component3_neg : compactSamplesD7Chunk099.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk099_component3 : compactSamplesD7Chunk099.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk099_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk099_component3_neg)

theorem compactSamplesD7Chunk099_checked : compactSamplesD7Chunk099.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk099_component0 compactSamplesD7Chunk099_component1 compactSamplesD7Chunk099_component2 compactSamplesD7Chunk099_component3

def compactSamplesD7Chunk100 : List (CompactSampleData 7) := [
  ⟨⟨![8791, 8806, 8811, 9245, 9265, 9704, 10178], 18⟩, ⟨⟨34430000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34440000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk100_component0_pos : compactSamplesD7Chunk100.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk100_component0_neg : compactSamplesD7Chunk100.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk100_component0 : compactSamplesD7Chunk100.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk100_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk100_component0_neg)

theorem compactSamplesD7Chunk100_component1_pos : compactSamplesD7Chunk100.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk100_component1_neg : compactSamplesD7Chunk100.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk100_component1 : compactSamplesD7Chunk100.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk100_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk100_component1_neg)

theorem compactSamplesD7Chunk100_component2_pos : compactSamplesD7Chunk100.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk100_component2_neg : compactSamplesD7Chunk100.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk100_component2 : compactSamplesD7Chunk100.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk100_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk100_component2_neg)

theorem compactSamplesD7Chunk100_component3_pos : compactSamplesD7Chunk100.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk100_component3_neg : compactSamplesD7Chunk100.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk100_component3 : compactSamplesD7Chunk100.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk100_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk100_component3_neg)

theorem compactSamplesD7Chunk100_checked : compactSamplesD7Chunk100.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk100_component0 compactSamplesD7Chunk100_component1 compactSamplesD7Chunk100_component2 compactSamplesD7Chunk100_component3

end Goldbach.DS6.Finite
