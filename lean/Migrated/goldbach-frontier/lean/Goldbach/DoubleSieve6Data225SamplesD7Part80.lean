import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk159 : List (CompactSampleData 7) := [
  ⟨⟨![20728, 21119, 21412, 21934, 22352, 22735, 24520], 43⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

theorem compactSamplesD7Chunk159_component0_pos : compactSamplesD7Chunk159.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk159_component0_neg : compactSamplesD7Chunk159.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk159_component0 : compactSamplesD7Chunk159.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk159_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk159_component0_neg)

theorem compactSamplesD7Chunk159_component1_pos : compactSamplesD7Chunk159.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk159_component1_neg : compactSamplesD7Chunk159.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk159_component1 : compactSamplesD7Chunk159.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk159_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk159_component1_neg)

theorem compactSamplesD7Chunk159_component2_pos : compactSamplesD7Chunk159.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk159_component2_neg : compactSamplesD7Chunk159.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk159_component2 : compactSamplesD7Chunk159.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk159_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk159_component2_neg)

theorem compactSamplesD7Chunk159_component3_pos : compactSamplesD7Chunk159.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk159_component3_neg : compactSamplesD7Chunk159.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk159_component3 : compactSamplesD7Chunk159.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk159_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk159_component3_neg)

theorem compactSamplesD7Chunk159_checked : compactSamplesD7Chunk159.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk159_component0 compactSamplesD7Chunk159_component1 compactSamplesD7Chunk159_component2 compactSamplesD7Chunk159_component3

def compactSamplesD7Chunk160 : List (CompactSampleData 7) := [
  ⟨⟨![15681, 16072, 16365, 17025, 17355, 17506, 18796], 33⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30804444432, 30955555450⟩, ⟨29760000000, 29510000000⟩, ⟨29760000000, 28868730330⟩⟩⟩]

theorem compactSamplesD7Chunk160_component0_pos : compactSamplesD7Chunk160.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk160_component0_neg : compactSamplesD7Chunk160.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk160_component0 : compactSamplesD7Chunk160.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk160_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk160_component0_neg)

theorem compactSamplesD7Chunk160_component1_pos : compactSamplesD7Chunk160.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk160_component1_neg : compactSamplesD7Chunk160.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk160_component1 : compactSamplesD7Chunk160.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk160_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk160_component1_neg)

theorem compactSamplesD7Chunk160_component2_pos : compactSamplesD7Chunk160.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk160_component2_neg : compactSamplesD7Chunk160.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk160_component2 : compactSamplesD7Chunk160.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk160_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk160_component2_neg)

theorem compactSamplesD7Chunk160_component3_pos : compactSamplesD7Chunk160.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk160_component3_neg : compactSamplesD7Chunk160.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk160_component3 : compactSamplesD7Chunk160.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk160_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk160_component3_neg)

theorem compactSamplesD7Chunk160_checked : compactSamplesD7Chunk160.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk160_component0 compactSamplesD7Chunk160_component1 compactSamplesD7Chunk160_component2 compactSamplesD7Chunk160_component3

end Goldbach.DS6.Finite
