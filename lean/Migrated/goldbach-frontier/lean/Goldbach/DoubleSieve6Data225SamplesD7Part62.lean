import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk123 : List (CompactSampleData 7) := [
  ⟨⟨![7493, 7562, 8286, 8332, 8378, 8447, 9102], 16⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30675555544, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28884127150⟩⟩⟩]

theorem compactSamplesD7Chunk123_component0_pos : compactSamplesD7Chunk123.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk123_component0_neg : compactSamplesD7Chunk123.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk123_component0 : compactSamplesD7Chunk123.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk123_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk123_component0_neg)

theorem compactSamplesD7Chunk123_component1_pos : compactSamplesD7Chunk123.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk123_component1_neg : compactSamplesD7Chunk123.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk123_component1 : compactSamplesD7Chunk123.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk123_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk123_component1_neg)

theorem compactSamplesD7Chunk123_component2_pos : compactSamplesD7Chunk123.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk123_component2_neg : compactSamplesD7Chunk123.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk123_component2 : compactSamplesD7Chunk123.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk123_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk123_component2_neg)

theorem compactSamplesD7Chunk123_component3_pos : compactSamplesD7Chunk123.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk123_component3_neg : compactSamplesD7Chunk123.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk123_component3 : compactSamplesD7Chunk123.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk123_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk123_component3_neg)

theorem compactSamplesD7Chunk123_checked : compactSamplesD7Chunk123.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk123_component0 compactSamplesD7Chunk123_component1 compactSamplesD7Chunk123_component2 compactSamplesD7Chunk123_component3

def compactSamplesD7Chunk124 : List (CompactSampleData 7) := [
  ⟨⟨![7934, 8003, 8824, 8870, 8893, 9008, 9668], 17⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30706666656, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28879682706⟩⟩⟩]

theorem compactSamplesD7Chunk124_component0_pos : compactSamplesD7Chunk124.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk124_component0_neg : compactSamplesD7Chunk124.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk124_component0 : compactSamplesD7Chunk124.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk124_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk124_component0_neg)

theorem compactSamplesD7Chunk124_component1_pos : compactSamplesD7Chunk124.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk124_component1_neg : compactSamplesD7Chunk124.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk124_component1 : compactSamplesD7Chunk124.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk124_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk124_component1_neg)

theorem compactSamplesD7Chunk124_component2_pos : compactSamplesD7Chunk124.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk124_component2_neg : compactSamplesD7Chunk124.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk124_component2 : compactSamplesD7Chunk124.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk124_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk124_component2_neg)

theorem compactSamplesD7Chunk124_component3_pos : compactSamplesD7Chunk124.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk124_component3_neg : compactSamplesD7Chunk124.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk124_component3 : compactSamplesD7Chunk124.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk124_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk124_component3_neg)

theorem compactSamplesD7Chunk124_checked : compactSamplesD7Chunk124.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk124_component0 compactSamplesD7Chunk124_component1 compactSamplesD7Chunk124_component2 compactSamplesD7Chunk124_component3

end Goldbach.DS6.Finite
