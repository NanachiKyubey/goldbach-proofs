import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk161 : List (CompactSampleData 7) := [
  ⟨⟨![12487, 12851, 13055, 13157, 13463, 13667, 14920], 26⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29520000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

theorem compactSamplesD7Chunk161_component0_pos : compactSamplesD7Chunk161.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk161_component0_neg : compactSamplesD7Chunk161.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk161_component0 : compactSamplesD7Chunk161.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk161_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk161_component0_neg)

theorem compactSamplesD7Chunk161_component1_pos : compactSamplesD7Chunk161.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk161_component1_neg : compactSamplesD7Chunk161.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk161_component1 : compactSamplesD7Chunk161.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk161_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk161_component1_neg)

theorem compactSamplesD7Chunk161_component2_pos : compactSamplesD7Chunk161.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk161_component2_neg : compactSamplesD7Chunk161.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk161_component2 : compactSamplesD7Chunk161.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk161_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk161_component2_neg)

theorem compactSamplesD7Chunk161_component3_pos : compactSamplesD7Chunk161.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk161_component3_neg : compactSamplesD7Chunk161.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk161_component3 : compactSamplesD7Chunk161.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk161_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk161_component3_neg)

theorem compactSamplesD7Chunk161_checked : compactSamplesD7Chunk161.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk161_component0 compactSamplesD7Chunk161_component1 compactSamplesD7Chunk161_component2 compactSamplesD7Chunk161_component3

def compactSamplesD7Chunk162 : List (CompactSampleData 7) := [
  ⟨⟨![29194, 29343, 29636, 30871, 31047, 31481, 34428], 60⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29520000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

theorem compactSamplesD7Chunk162_component0_pos : compactSamplesD7Chunk162.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk162_component0_neg : compactSamplesD7Chunk162.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk162_component0 : compactSamplesD7Chunk162.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk162_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk162_component0_neg)

theorem compactSamplesD7Chunk162_component1_pos : compactSamplesD7Chunk162.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk162_component1_neg : compactSamplesD7Chunk162.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk162_component1 : compactSamplesD7Chunk162.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk162_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk162_component1_neg)

theorem compactSamplesD7Chunk162_component2_pos : compactSamplesD7Chunk162.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk162_component2_neg : compactSamplesD7Chunk162.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk162_component2 : compactSamplesD7Chunk162.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk162_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk162_component2_neg)

theorem compactSamplesD7Chunk162_component3_pos : compactSamplesD7Chunk162.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk162_component3_neg : compactSamplesD7Chunk162.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk162_component3 : compactSamplesD7Chunk162.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk162_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk162_component3_neg)

theorem compactSamplesD7Chunk162_checked : compactSamplesD7Chunk162.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk162_component0 compactSamplesD7Chunk162_component1 compactSamplesD7Chunk162_component2 compactSamplesD7Chunk162_component3

end Goldbach.DS6.Finite
