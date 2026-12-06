import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk177 : List (CompactSampleData 7) := [
  ⟨⟨![19257, 19647, 19776, 19923, 20473, 21989, 22935], 40⟩, ⟨⟨29510000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29650000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

theorem compactSamplesD7Chunk177_component0_pos : compactSamplesD7Chunk177.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk177_component0_neg : compactSamplesD7Chunk177.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk177_component0 : compactSamplesD7Chunk177.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk177_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk177_component0_neg)

theorem compactSamplesD7Chunk177_component1_pos : compactSamplesD7Chunk177.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk177_component1_neg : compactSamplesD7Chunk177.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk177_component1 : compactSamplesD7Chunk177.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk177_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk177_component1_neg)

theorem compactSamplesD7Chunk177_component2_pos : compactSamplesD7Chunk177.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk177_component2_neg : compactSamplesD7Chunk177.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk177_component2 : compactSamplesD7Chunk177.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk177_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk177_component2_neg)

theorem compactSamplesD7Chunk177_component3_pos : compactSamplesD7Chunk177.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk177_component3_neg : compactSamplesD7Chunk177.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk177_component3 : compactSamplesD7Chunk177.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk177_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk177_component3_neg)

theorem compactSamplesD7Chunk177_checked : compactSamplesD7Chunk177.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk177_component0 compactSamplesD7Chunk177_component1 compactSamplesD7Chunk177_component2 compactSamplesD7Chunk177_component3

def compactSamplesD7Chunk178 : List (CompactSampleData 7) := [
  ⟨⟨![14249, 14658, 14778, 14999, 15562, 16571, 17183], 30⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

theorem compactSamplesD7Chunk178_component0_pos : compactSamplesD7Chunk178.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk178_component0_neg : compactSamplesD7Chunk178.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk178_component0 : compactSamplesD7Chunk178.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk178_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk178_component0_neg)

theorem compactSamplesD7Chunk178_component1_pos : compactSamplesD7Chunk178.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk178_component1_neg : compactSamplesD7Chunk178.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk178_component1 : compactSamplesD7Chunk178.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk178_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk178_component1_neg)

theorem compactSamplesD7Chunk178_component2_pos : compactSamplesD7Chunk178.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk178_component2_neg : compactSamplesD7Chunk178.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk178_component2 : compactSamplesD7Chunk178.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk178_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk178_component2_neg)

theorem compactSamplesD7Chunk178_component3_pos : compactSamplesD7Chunk178.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk178_component3_neg : compactSamplesD7Chunk178.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk178_component3 : compactSamplesD7Chunk178.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk178_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk178_component3_neg)

theorem compactSamplesD7Chunk178_checked : compactSamplesD7Chunk178.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk178_component0 compactSamplesD7Chunk178_component1 compactSamplesD7Chunk178_component2 compactSamplesD7Chunk178_component3

end Goldbach.DS6.Finite
