import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk247 : List (CompactSampleData 7) := [
  ⟨⟨![5141, 5289, 5326, 5474, 5548, 6300, 6522], 11⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk247_component0_pos : compactSamplesD7Chunk247.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk247_component0_neg : compactSamplesD7Chunk247.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk247_component0 : compactSamplesD7Chunk247.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk247_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk247_component0_neg)

theorem compactSamplesD7Chunk247_component1_pos : compactSamplesD7Chunk247.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk247_component1_neg : compactSamplesD7Chunk247.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk247_component1 : compactSamplesD7Chunk247.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk247_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk247_component1_neg)

theorem compactSamplesD7Chunk247_component2_pos : compactSamplesD7Chunk247.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk247_component2_neg : compactSamplesD7Chunk247.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk247_component2 : compactSamplesD7Chunk247.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk247_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk247_component2_neg)

theorem compactSamplesD7Chunk247_component3_pos : compactSamplesD7Chunk247.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk247_component3_neg : compactSamplesD7Chunk247.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk247_component3 : compactSamplesD7Chunk247.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk247_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk247_component3_neg)

theorem compactSamplesD7Chunk247_checked : compactSamplesD7Chunk247.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk247_component0 compactSamplesD7Chunk247_component1 compactSamplesD7Chunk247_component2 compactSamplesD7Chunk247_component3

def compactSamplesD7Chunk248 : List (CompactSampleData 7) := [
  ⟨⟨![6570, 6792, 6829, 6866, 6940, 7998, 8405], 14⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk248_component0_pos : compactSamplesD7Chunk248.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk248_component0_neg : compactSamplesD7Chunk248.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk248_component0 : compactSamplesD7Chunk248.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk248_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk248_component0_neg)

theorem compactSamplesD7Chunk248_component1_pos : compactSamplesD7Chunk248.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk248_component1_neg : compactSamplesD7Chunk248.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk248_component1 : compactSamplesD7Chunk248.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk248_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk248_component1_neg)

theorem compactSamplesD7Chunk248_component2_pos : compactSamplesD7Chunk248.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk248_component2_neg : compactSamplesD7Chunk248.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk248_component2 : compactSamplesD7Chunk248.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk248_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk248_component2_neg)

theorem compactSamplesD7Chunk248_component3_pos : compactSamplesD7Chunk248.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk248_component3_neg : compactSamplesD7Chunk248.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk248_component3 : compactSamplesD7Chunk248.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk248_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk248_component3_neg)

theorem compactSamplesD7Chunk248_checked : compactSamplesD7Chunk248.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk248_component0 compactSamplesD7Chunk248_component1 compactSamplesD7Chunk248_component2 compactSamplesD7Chunk248_component3

end Goldbach.DS6.Finite
