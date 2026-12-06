import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk187 : List (CompactSampleData 7) := [
  ⟨⟨![35275, 35592, 35888, 36215, 37823, 39989, 42018], 73⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29630000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

theorem compactSamplesD7Chunk187_component0_pos : compactSamplesD7Chunk187.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk187_component0_neg : compactSamplesD7Chunk187.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk187_component0 : compactSamplesD7Chunk187.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk187_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk187_component0_neg)

theorem compactSamplesD7Chunk187_component1_pos : compactSamplesD7Chunk187.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk187_component1_neg : compactSamplesD7Chunk187.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk187_component1 : compactSamplesD7Chunk187.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk187_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk187_component1_neg)

theorem compactSamplesD7Chunk187_component2_pos : compactSamplesD7Chunk187.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk187_component2_neg : compactSamplesD7Chunk187.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk187_component2 : compactSamplesD7Chunk187.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk187_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk187_component2_neg)

theorem compactSamplesD7Chunk187_component3_pos : compactSamplesD7Chunk187.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk187_component3_neg : compactSamplesD7Chunk187.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk187_component3 : compactSamplesD7Chunk187.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk187_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk187_component3_neg)

theorem compactSamplesD7Chunk187_checked : compactSamplesD7Chunk187.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk187_component0 compactSamplesD7Chunk187_component1 compactSamplesD7Chunk187_component2 compactSamplesD7Chunk187_component3

def compactSamplesD7Chunk188 : List (CompactSampleData 7) := [
  ⟨⟨![28291, 28636, 28937, 29402, 30843, 32409, 33882], 59⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

theorem compactSamplesD7Chunk188_component0_pos : compactSamplesD7Chunk188.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk188_component0_neg : compactSamplesD7Chunk188.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk188_component0 : compactSamplesD7Chunk188.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk188_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk188_component0_neg)

theorem compactSamplesD7Chunk188_component1_pos : compactSamplesD7Chunk188.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk188_component1_neg : compactSamplesD7Chunk188.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk188_component1 : compactSamplesD7Chunk188.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk188_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk188_component1_neg)

theorem compactSamplesD7Chunk188_component2_pos : compactSamplesD7Chunk188.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk188_component2_neg : compactSamplesD7Chunk188.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk188_component2 : compactSamplesD7Chunk188.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk188_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk188_component2_neg)

theorem compactSamplesD7Chunk188_component3_pos : compactSamplesD7Chunk188.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk188_component3_neg : compactSamplesD7Chunk188.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk188_component3 : compactSamplesD7Chunk188.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk188_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk188_component3_neg)

theorem compactSamplesD7Chunk188_checked : compactSamplesD7Chunk188.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk188_component0 compactSamplesD7Chunk188_component1 compactSamplesD7Chunk188_component2 compactSamplesD7Chunk188_component3

end Goldbach.DS6.Finite
