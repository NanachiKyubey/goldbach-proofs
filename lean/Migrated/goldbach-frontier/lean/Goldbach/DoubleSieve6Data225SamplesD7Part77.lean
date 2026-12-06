import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk153 : List (CompactSampleData 7) := [
  ⟨⟨![19101, 19614, 19813, 20099, 21287, 21402, 22684], 40⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

theorem compactSamplesD7Chunk153_component0_pos : compactSamplesD7Chunk153.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk153_component0_neg : compactSamplesD7Chunk153.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk153_component0 : compactSamplesD7Chunk153.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk153_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk153_component0_neg)

theorem compactSamplesD7Chunk153_component1_pos : compactSamplesD7Chunk153.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk153_component1_neg : compactSamplesD7Chunk153.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk153_component1 : compactSamplesD7Chunk153.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk153_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk153_component1_neg)

theorem compactSamplesD7Chunk153_component2_pos : compactSamplesD7Chunk153.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk153_component2_neg : compactSamplesD7Chunk153.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk153_component2 : compactSamplesD7Chunk153.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk153_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk153_component2_neg)

theorem compactSamplesD7Chunk153_component3_pos : compactSamplesD7Chunk153.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk153_component3_neg : compactSamplesD7Chunk153.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk153_component3 : compactSamplesD7Chunk153.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk153_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk153_component3_neg)

theorem compactSamplesD7Chunk153_checked : compactSamplesD7Chunk153.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk153_component0 compactSamplesD7Chunk153_component1 compactSamplesD7Chunk153_component2 compactSamplesD7Chunk153_component3

def compactSamplesD7Chunk154 : List (CompactSampleData 7) := [
  ⟨⟨![13729, 14232, 14463, 14499, 15497, 15530, 16450], 29⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30755555544, 30955555450⟩, ⟨29760000000, 29520000000⟩, ⟨29760000000, 28874206518⟩⟩⟩]

theorem compactSamplesD7Chunk154_component0_pos : compactSamplesD7Chunk154.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk154_component0_neg : compactSamplesD7Chunk154.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk154_component0 : compactSamplesD7Chunk154.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk154_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk154_component0_neg)

theorem compactSamplesD7Chunk154_component1_pos : compactSamplesD7Chunk154.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk154_component1_neg : compactSamplesD7Chunk154.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk154_component1 : compactSamplesD7Chunk154.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk154_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk154_component1_neg)

theorem compactSamplesD7Chunk154_component2_pos : compactSamplesD7Chunk154.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk154_component2_neg : compactSamplesD7Chunk154.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk154_component2 : compactSamplesD7Chunk154.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk154_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk154_component2_neg)

theorem compactSamplesD7Chunk154_component3_pos : compactSamplesD7Chunk154.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk154_component3_neg : compactSamplesD7Chunk154.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk154_component3 : compactSamplesD7Chunk154.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk154_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk154_component3_neg)

theorem compactSamplesD7Chunk154_checked : compactSamplesD7Chunk154.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk154_component0 compactSamplesD7Chunk154_component1 compactSamplesD7Chunk154_component2 compactSamplesD7Chunk154_component3

end Goldbach.DS6.Finite
