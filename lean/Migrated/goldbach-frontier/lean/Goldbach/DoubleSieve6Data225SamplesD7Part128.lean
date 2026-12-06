import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk255 : List (CompactSampleData 7) := [
  ⟨⟨![6607, 6755, 6792, 6866, 7273, 7998, 8109], 14⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk255_component0_pos : compactSamplesD7Chunk255.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk255_component0_neg : compactSamplesD7Chunk255.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk255_component0 : compactSamplesD7Chunk255.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk255_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk255_component0_neg)

theorem compactSamplesD7Chunk255_component1_pos : compactSamplesD7Chunk255.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk255_component1_neg : compactSamplesD7Chunk255.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk255_component1 : compactSamplesD7Chunk255.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk255_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk255_component1_neg)

theorem compactSamplesD7Chunk255_component2_pos : compactSamplesD7Chunk255.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk255_component2_neg : compactSamplesD7Chunk255.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk255_component2 : compactSamplesD7Chunk255.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk255_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk255_component2_neg)

theorem compactSamplesD7Chunk255_component3_pos : compactSamplesD7Chunk255.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk255_component3_neg : compactSamplesD7Chunk255.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk255_component3 : compactSamplesD7Chunk255.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk255_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk255_component3_neg)

theorem compactSamplesD7Chunk255_checked : compactSamplesD7Chunk255.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk255_component0 compactSamplesD7Chunk255_component1 compactSamplesD7Chunk255_component2 compactSamplesD7Chunk255_component3

def compactSamplesD7Chunk256 : List (CompactSampleData 7) := [
  ⟨⟨![9038, 9149, 9186, 9334, 9519, 10828, 11346], 19⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk256_component0_pos : compactSamplesD7Chunk256.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk256_component0_neg : compactSamplesD7Chunk256.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk256_component0 : compactSamplesD7Chunk256.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk256_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk256_component0_neg)

theorem compactSamplesD7Chunk256_component1_pos : compactSamplesD7Chunk256.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk256_component1_neg : compactSamplesD7Chunk256.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk256_component1 : compactSamplesD7Chunk256.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk256_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk256_component1_neg)

theorem compactSamplesD7Chunk256_component2_pos : compactSamplesD7Chunk256.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk256_component2_neg : compactSamplesD7Chunk256.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk256_component2 : compactSamplesD7Chunk256.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk256_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk256_component2_neg)

theorem compactSamplesD7Chunk256_component3_pos : compactSamplesD7Chunk256.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk256_component3_neg : compactSamplesD7Chunk256.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk256_component3 : compactSamplesD7Chunk256.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk256_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk256_component3_neg)

theorem compactSamplesD7Chunk256_checked : compactSamplesD7Chunk256.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk256_component0 compactSamplesD7Chunk256_component1 compactSamplesD7Chunk256_component2 compactSamplesD7Chunk256_component3

end Goldbach.DS6.Finite
