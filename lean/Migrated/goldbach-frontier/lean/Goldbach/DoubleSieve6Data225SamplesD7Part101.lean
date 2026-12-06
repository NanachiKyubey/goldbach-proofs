import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk201 : List (CompactSampleData 7) := [
  ⟨⟨![17852, 17970, 18242, 18492, 18617, 20046, 21981], 37⟩, ⟨⟨29750000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

theorem compactSamplesD7Chunk201_component0_pos : compactSamplesD7Chunk201.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk201_component0_neg : compactSamplesD7Chunk201.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk201_component0 : compactSamplesD7Chunk201.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk201_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk201_component0_neg)

theorem compactSamplesD7Chunk201_component1_pos : compactSamplesD7Chunk201.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk201_component1_neg : compactSamplesD7Chunk201.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk201_component1 : compactSamplesD7Chunk201.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk201_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk201_component1_neg)

theorem compactSamplesD7Chunk201_component2_pos : compactSamplesD7Chunk201.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk201_component2_neg : compactSamplesD7Chunk201.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk201_component2 : compactSamplesD7Chunk201.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk201_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk201_component2_neg)

theorem compactSamplesD7Chunk201_component3_pos : compactSamplesD7Chunk201.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk201_component3_neg : compactSamplesD7Chunk201.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk201_component3 : compactSamplesD7Chunk201.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk201_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk201_component3_neg)

theorem compactSamplesD7Chunk201_checked : compactSamplesD7Chunk201.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk201_component0 compactSamplesD7Chunk201_component1 compactSamplesD7Chunk201_component2 compactSamplesD7Chunk201_component3

def compactSamplesD7Chunk202 : List (CompactSampleData 7) := [
  ⟨⟨![19457, 19575, 19634, 19884, 20009, 21540, 23901], 40⟩, ⟨⟨29790000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29510000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

theorem compactSamplesD7Chunk202_component0_pos : compactSamplesD7Chunk202.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk202_component0_neg : compactSamplesD7Chunk202.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk202_component0 : compactSamplesD7Chunk202.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk202_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk202_component0_neg)

theorem compactSamplesD7Chunk202_component1_pos : compactSamplesD7Chunk202.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk202_component1_neg : compactSamplesD7Chunk202.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk202_component1 : compactSamplesD7Chunk202.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk202_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk202_component1_neg)

theorem compactSamplesD7Chunk202_component2_pos : compactSamplesD7Chunk202.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk202_component2_neg : compactSamplesD7Chunk202.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk202_component2 : compactSamplesD7Chunk202.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk202_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk202_component2_neg)

theorem compactSamplesD7Chunk202_component3_pos : compactSamplesD7Chunk202.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk202_component3_neg : compactSamplesD7Chunk202.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk202_component3 : compactSamplesD7Chunk202.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk202_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk202_component3_neg)

theorem compactSamplesD7Chunk202_checked : compactSamplesD7Chunk202.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk202_component0 compactSamplesD7Chunk202_component1 compactSamplesD7Chunk202_component2 compactSamplesD7Chunk202_component3

end Goldbach.DS6.Finite
