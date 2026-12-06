import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk171 : List (CompactSampleData 7) := [
  ⟨⟨![9149, 9186, 9334, 9519, 9704, 10643, 10865], 19⟩, ⟨⟨29510000000, 29640000000⟩, ⟨30644444432, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28888571594⟩⟩⟩]

theorem compactSamplesD7Chunk171_component0_pos : compactSamplesD7Chunk171.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk171_component0_neg : compactSamplesD7Chunk171.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk171_component0 : compactSamplesD7Chunk171.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk171_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk171_component0_neg)

theorem compactSamplesD7Chunk171_component1_pos : compactSamplesD7Chunk171.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk171_component1_neg : compactSamplesD7Chunk171.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk171_component1 : compactSamplesD7Chunk171.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk171_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk171_component1_neg)

theorem compactSamplesD7Chunk171_component2_pos : compactSamplesD7Chunk171.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk171_component2_neg : compactSamplesD7Chunk171.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk171_component2 : compactSamplesD7Chunk171.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk171_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk171_component2_neg)

theorem compactSamplesD7Chunk171_component3_pos : compactSamplesD7Chunk171.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk171_component3_neg : compactSamplesD7Chunk171.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk171_component3 : compactSamplesD7Chunk171.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk171_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk171_component3_neg)

theorem compactSamplesD7Chunk171_checked : compactSamplesD7Chunk171.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk171_component0 compactSamplesD7Chunk171_component1 compactSamplesD7Chunk171_component2 compactSamplesD7Chunk171_component3

def compactSamplesD7Chunk172 : List (CompactSampleData 7) := [
  ⟨⟨![7182, 7219, 7404, 7478, 7700, 8453, 8564], 15⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30675555544, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28884127150⟩⟩⟩]

theorem compactSamplesD7Chunk172_component0_pos : compactSamplesD7Chunk172.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk172_component0_neg : compactSamplesD7Chunk172.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk172_component0 : compactSamplesD7Chunk172.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk172_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk172_component0_neg)

theorem compactSamplesD7Chunk172_component1_pos : compactSamplesD7Chunk172.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk172_component1_neg : compactSamplesD7Chunk172.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk172_component1 : compactSamplesD7Chunk172.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk172_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk172_component1_neg)

theorem compactSamplesD7Chunk172_component2_pos : compactSamplesD7Chunk172.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk172_component2_neg : compactSamplesD7Chunk172.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk172_component2 : compactSamplesD7Chunk172.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk172_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk172_component2_neg)

theorem compactSamplesD7Chunk172_component3_pos : compactSamplesD7Chunk172.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk172_component3_neg : compactSamplesD7Chunk172.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk172_component3 : compactSamplesD7Chunk172.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk172_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk172_component3_neg)

theorem compactSamplesD7Chunk172_checked : compactSamplesD7Chunk172.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk172_component0 compactSamplesD7Chunk172_component1 compactSamplesD7Chunk172_component2 compactSamplesD7Chunk172_component3

end Goldbach.DS6.Finite
