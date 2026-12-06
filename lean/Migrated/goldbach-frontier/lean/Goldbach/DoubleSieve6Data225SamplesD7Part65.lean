import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk129 : List (CompactSampleData 7) := [
  ⟨⟨![11684, 12152, 12686, 12802, 13215, 13247, 14214], 25⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

theorem compactSamplesD7Chunk129_component0_pos : compactSamplesD7Chunk129.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk129_component0_neg : compactSamplesD7Chunk129.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk129_component0 : compactSamplesD7Chunk129.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk129_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk129_component0_neg)

theorem compactSamplesD7Chunk129_component1_pos : compactSamplesD7Chunk129.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk129_component1_neg : compactSamplesD7Chunk129.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk129_component1 : compactSamplesD7Chunk129.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk129_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk129_component1_neg)

theorem compactSamplesD7Chunk129_component2_pos : compactSamplesD7Chunk129.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk129_component2_neg : compactSamplesD7Chunk129.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk129_component2 : compactSamplesD7Chunk129.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk129_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk129_component2_neg)

theorem compactSamplesD7Chunk129_component3_pos : compactSamplesD7Chunk129.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk129_component3_neg : compactSamplesD7Chunk129.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk129_component3 : compactSamplesD7Chunk129.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk129_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk129_component3_neg)

theorem compactSamplesD7Chunk129_checked : compactSamplesD7Chunk129.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk129_component0 compactSamplesD7Chunk129_component1 compactSamplesD7Chunk129_component2 compactSamplesD7Chunk129_component3

def compactSamplesD7Chunk130 : List (CompactSampleData 7) := [
  ⟨⟨![10704, 11172, 11682, 11746, 12191, 12223, 13082], 23⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

theorem compactSamplesD7Chunk130_component0_pos : compactSamplesD7Chunk130.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk130_component0_neg : compactSamplesD7Chunk130.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk130_component0 : compactSamplesD7Chunk130.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk130_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk130_component0_neg)

theorem compactSamplesD7Chunk130_component1_pos : compactSamplesD7Chunk130.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk130_component1_neg : compactSamplesD7Chunk130.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk130_component1 : compactSamplesD7Chunk130.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk130_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk130_component1_neg)

theorem compactSamplesD7Chunk130_component2_pos : compactSamplesD7Chunk130.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk130_component2_neg : compactSamplesD7Chunk130.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk130_component2 : compactSamplesD7Chunk130.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk130_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk130_component2_neg)

theorem compactSamplesD7Chunk130_component3_pos : compactSamplesD7Chunk130.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk130_component3_neg : compactSamplesD7Chunk130.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk130_component3 : compactSamplesD7Chunk130.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk130_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk130_component3_neg)

theorem compactSamplesD7Chunk130_checked : compactSamplesD7Chunk130.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk130_component0 compactSamplesD7Chunk130_component1 compactSamplesD7Chunk130_component2 compactSamplesD7Chunk130_component3

end Goldbach.DS6.Finite
