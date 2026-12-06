import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk157 : List (CompactSampleData 7) := [
  ⟨⟨![14661, 14968, 15612, 15694, 16482, 16555, 17628], 31⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30795555544, 30955555450⟩, ⟨29760000000, 29500000000⟩, ⟨29760000000, 28869246202⟩⟩⟩]

theorem compactSamplesD7Chunk157_component0_pos : compactSamplesD7Chunk157.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk157_component0_neg : compactSamplesD7Chunk157.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk157_component0 : compactSamplesD7Chunk157.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk157_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk157_component0_neg)

theorem compactSamplesD7Chunk157_component1_pos : compactSamplesD7Chunk157.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk157_component1_neg : compactSamplesD7Chunk157.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk157_component1 : compactSamplesD7Chunk157.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk157_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk157_component1_neg)

theorem compactSamplesD7Chunk157_component2_pos : compactSamplesD7Chunk157.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk157_component2_neg : compactSamplesD7Chunk157.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk157_component2 : compactSamplesD7Chunk157.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk157_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk157_component2_neg)

theorem compactSamplesD7Chunk157_component3_pos : compactSamplesD7Chunk157.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk157_component3_neg : compactSamplesD7Chunk157.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk157_component3 : compactSamplesD7Chunk157.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk157_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk157_component3_neg)

theorem compactSamplesD7Chunk157_checked : compactSamplesD7Chunk157.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk157_component0 compactSamplesD7Chunk157_component1 compactSamplesD7Chunk157_component2 compactSamplesD7Chunk157_component3

def compactSamplesD7Chunk158 : List (CompactSampleData 7) := [
  ⟨⟨![7002, 7464, 7473, 7491, 8028, 8034, 8508], 15⟩, ⟨⟨29720000000, 29640000000⟩, ⟨30786666656, 30955555450⟩, ⟨29760000000, 29490000000⟩, ⟨29760000000, 28869762074⟩⟩⟩]

theorem compactSamplesD7Chunk158_component0_pos : compactSamplesD7Chunk158.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk158_component0_neg : compactSamplesD7Chunk158.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk158_component0 : compactSamplesD7Chunk158.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk158_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk158_component0_neg)

theorem compactSamplesD7Chunk158_component1_pos : compactSamplesD7Chunk158.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk158_component1_neg : compactSamplesD7Chunk158.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk158_component1 : compactSamplesD7Chunk158.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk158_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk158_component1_neg)

theorem compactSamplesD7Chunk158_component2_pos : compactSamplesD7Chunk158.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk158_component2_neg : compactSamplesD7Chunk158.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk158_component2 : compactSamplesD7Chunk158.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk158_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk158_component2_neg)

theorem compactSamplesD7Chunk158_component3_pos : compactSamplesD7Chunk158.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk158_component3_neg : compactSamplesD7Chunk158.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk158_component3 : compactSamplesD7Chunk158.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk158_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk158_component3_neg)

theorem compactSamplesD7Chunk158_checked : compactSamplesD7Chunk158.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk158_component0 compactSamplesD7Chunk158_component1 compactSamplesD7Chunk158_component2 compactSamplesD7Chunk158_component3

end Goldbach.DS6.Finite
