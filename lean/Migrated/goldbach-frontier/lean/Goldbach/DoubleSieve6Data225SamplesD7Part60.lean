import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk119 : List (CompactSampleData 7) := [
  ⟨⟨![8885, 8931, 9877, 9923, 9946, 10038, 10800], 19⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30666666656, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28884643022⟩⟩⟩]

theorem compactSamplesD7Chunk119_component0_pos : compactSamplesD7Chunk119.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk119_component0_neg : compactSamplesD7Chunk119.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk119_component0 : compactSamplesD7Chunk119.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk119_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk119_component0_neg)

theorem compactSamplesD7Chunk119_component1_pos : compactSamplesD7Chunk119.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk119_component1_neg : compactSamplesD7Chunk119.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk119_component1 : compactSamplesD7Chunk119.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk119_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk119_component1_neg)

theorem compactSamplesD7Chunk119_component2_pos : compactSamplesD7Chunk119.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk119_component2_neg : compactSamplesD7Chunk119.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk119_component2 : compactSamplesD7Chunk119.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk119_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk119_component2_neg)

theorem compactSamplesD7Chunk119_component3_pos : compactSamplesD7Chunk119.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk119_component3_neg : compactSamplesD7Chunk119.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk119_component3 : compactSamplesD7Chunk119.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk119_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk119_component3_neg)

theorem compactSamplesD7Chunk119_checked : compactSamplesD7Chunk119.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk119_component0 compactSamplesD7Chunk119_component1 compactSamplesD7Chunk119_component2 compactSamplesD7Chunk119_component3

def compactSamplesD7Chunk120 : List (CompactSampleData 7) := [
  ⟨⟨![7447, 7493, 8332, 8378, 8401, 8447, 9102], 16⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30697777768, 30955555450⟩, ⟨29760000000, 29520000000⟩, ⟨29760000000, 28880198578⟩⟩⟩]

theorem compactSamplesD7Chunk120_component0_pos : compactSamplesD7Chunk120.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk120_component0_neg : compactSamplesD7Chunk120.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk120_component0 : compactSamplesD7Chunk120.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk120_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk120_component0_neg)

theorem compactSamplesD7Chunk120_component1_pos : compactSamplesD7Chunk120.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk120_component1_neg : compactSamplesD7Chunk120.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk120_component1 : compactSamplesD7Chunk120.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk120_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk120_component1_neg)

theorem compactSamplesD7Chunk120_component2_pos : compactSamplesD7Chunk120.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk120_component2_neg : compactSamplesD7Chunk120.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk120_component2 : compactSamplesD7Chunk120.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk120_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk120_component2_neg)

theorem compactSamplesD7Chunk120_component3_pos : compactSamplesD7Chunk120.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk120_component3_neg : compactSamplesD7Chunk120.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk120_component3 : compactSamplesD7Chunk120.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk120_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk120_component3_neg)

theorem compactSamplesD7Chunk120_checked : compactSamplesD7Chunk120.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk120_component0 compactSamplesD7Chunk120_component1 compactSamplesD7Chunk120_component2 compactSamplesD7Chunk120_component3

end Goldbach.DS6.Finite
