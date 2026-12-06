import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk049 : List (CompactSampleData 7) := [
  ⟨⟨![15816, 16214, 16483, 16589, 17491, 17823, 18384], 33⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk049_component0_pos : compactSamplesD7Chunk049.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk049_component0_neg : compactSamplesD7Chunk049.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk049_component0 : compactSamplesD7Chunk049.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk049_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk049_component0_neg)

theorem compactSamplesD7Chunk049_component1_pos : compactSamplesD7Chunk049.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk049_component1_neg : compactSamplesD7Chunk049.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk049_component1 : compactSamplesD7Chunk049.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk049_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk049_component1_neg)

theorem compactSamplesD7Chunk049_component2_pos : compactSamplesD7Chunk049.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk049_component2_neg : compactSamplesD7Chunk049.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk049_component2 : compactSamplesD7Chunk049.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk049_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk049_component2_neg)

theorem compactSamplesD7Chunk049_component3_pos : compactSamplesD7Chunk049.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk049_component3_neg : compactSamplesD7Chunk049.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk049_component3 : compactSamplesD7Chunk049.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk049_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk049_component3_neg)

theorem compactSamplesD7Chunk049_checked : compactSamplesD7Chunk049.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk049_component0 compactSamplesD7Chunk049_component1 compactSamplesD7Chunk049_component2 compactSamplesD7Chunk049_component3

def compactSamplesD7Chunk050 : List (CompactSampleData 7) := [
  ⟨⟨![21255, 21509, 22042, 22417, 22880, 23525, 24772], 44⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk050_component0_pos : compactSamplesD7Chunk050.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk050_component0_neg : compactSamplesD7Chunk050.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk050_component0 : compactSamplesD7Chunk050.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk050_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk050_component0_neg)

theorem compactSamplesD7Chunk050_component1_pos : compactSamplesD7Chunk050.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk050_component1_neg : compactSamplesD7Chunk050.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk050_component1 : compactSamplesD7Chunk050.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk050_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk050_component1_neg)

theorem compactSamplesD7Chunk050_component2_pos : compactSamplesD7Chunk050.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk050_component2_neg : compactSamplesD7Chunk050.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk050_component2 : compactSamplesD7Chunk050.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk050_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk050_component2_neg)

theorem compactSamplesD7Chunk050_component3_pos : compactSamplesD7Chunk050.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk050_component3_neg : compactSamplesD7Chunk050.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk050_component3 : compactSamplesD7Chunk050.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk050_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk050_component3_neg)

theorem compactSamplesD7Chunk050_checked : compactSamplesD7Chunk050.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk050_component0 compactSamplesD7Chunk050_component1 compactSamplesD7Chunk050_component2 compactSamplesD7Chunk050_component3

end Goldbach.DS6.Finite
