import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk141 : List (CompactSampleData 7) := [
  ⟨⟨![7493, 7516, 8286, 8332, 8355, 8516, 9102], 16⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30746666656, 30955555450⟩, ⟨29760000000, 29510000000⟩, ⟨29760000000, 28874722390⟩⟩⟩]

theorem compactSamplesD7Chunk141_component0_pos : compactSamplesD7Chunk141.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk141_component0_neg : compactSamplesD7Chunk141.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk141_component0 : compactSamplesD7Chunk141.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk141_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk141_component0_neg)

theorem compactSamplesD7Chunk141_component1_pos : compactSamplesD7Chunk141.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk141_component1_neg : compactSamplesD7Chunk141.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk141_component1 : compactSamplesD7Chunk141.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk141_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk141_component1_neg)

theorem compactSamplesD7Chunk141_component2_pos : compactSamplesD7Chunk141.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk141_component2_neg : compactSamplesD7Chunk141.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk141_component2 : compactSamplesD7Chunk141.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk141_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk141_component2_neg)

theorem compactSamplesD7Chunk141_component3_pos : compactSamplesD7Chunk141.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk141_component3_neg : compactSamplesD7Chunk141.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk141_component3 : compactSamplesD7Chunk141.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk141_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk141_component3_neg)

theorem compactSamplesD7Chunk141_checked : compactSamplesD7Chunk141.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk141_component0 compactSamplesD7Chunk141_component1 compactSamplesD7Chunk141_component2 compactSamplesD7Chunk141_component3

def compactSamplesD7Chunk142 : List (CompactSampleData 7) := [
  ⟨⟨![13398, 13947, 13974, 14016, 14604, 14977, 15884], 28⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

theorem compactSamplesD7Chunk142_component0_pos : compactSamplesD7Chunk142.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk142_component0_neg : compactSamplesD7Chunk142.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk142_component0 : compactSamplesD7Chunk142.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk142_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk142_component0_neg)

theorem compactSamplesD7Chunk142_component1_pos : compactSamplesD7Chunk142.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk142_component1_neg : compactSamplesD7Chunk142.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk142_component1 : compactSamplesD7Chunk142.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk142_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk142_component1_neg)

theorem compactSamplesD7Chunk142_component2_pos : compactSamplesD7Chunk142.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk142_component2_neg : compactSamplesD7Chunk142.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk142_component2 : compactSamplesD7Chunk142.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk142_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk142_component2_neg)

theorem compactSamplesD7Chunk142_component3_pos : compactSamplesD7Chunk142.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk142_component3_neg : compactSamplesD7Chunk142.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk142_component3 : compactSamplesD7Chunk142.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk142_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk142_component3_neg)

theorem compactSamplesD7Chunk142_checked : compactSamplesD7Chunk142.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk142_component0 compactSamplesD7Chunk142_component1 compactSamplesD7Chunk142_component2 compactSamplesD7Chunk142_component3

end Goldbach.DS6.Finite
