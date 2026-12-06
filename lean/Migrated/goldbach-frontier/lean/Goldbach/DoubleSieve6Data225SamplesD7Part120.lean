import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk239 : List (CompactSampleData 7) := [
  ⟨⟨![8611, 8722, 8796, 8833, 9055, 10262, 10521], 18⟩, ⟨⟨24710000000, 24890000000⟩, ⟨25613333328, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24088769962⟩⟩⟩]

theorem compactSamplesD7Chunk239_component0_pos : compactSamplesD7Chunk239.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk239_component0_neg : compactSamplesD7Chunk239.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk239_component0 : compactSamplesD7Chunk239.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk239_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk239_component0_neg)

theorem compactSamplesD7Chunk239_component1_pos : compactSamplesD7Chunk239.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk239_component1_neg : compactSamplesD7Chunk239.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk239_component1 : compactSamplesD7Chunk239.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk239_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk239_component1_neg)

theorem compactSamplesD7Chunk239_component2_pos : compactSamplesD7Chunk239.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk239_component2_neg : compactSamplesD7Chunk239.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk239_component2 : compactSamplesD7Chunk239.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk239_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk239_component2_neg)

theorem compactSamplesD7Chunk239_component3_pos : compactSamplesD7Chunk239.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk239_component3_neg : compactSamplesD7Chunk239.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk239_component3 : compactSamplesD7Chunk239.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk239_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk239_component3_neg)

theorem compactSamplesD7Chunk239_checked : compactSamplesD7Chunk239.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk239_component0 compactSamplesD7Chunk239_component1 compactSamplesD7Chunk239_component2 compactSamplesD7Chunk239_component3

def compactSamplesD7Chunk240 : List (CompactSampleData 7) := [
  ⟨⟨![7609, 7720, 7794, 7905, 8127, 9130, 9315], 16⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

theorem compactSamplesD7Chunk240_component0_pos : compactSamplesD7Chunk240.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk240_component0_neg : compactSamplesD7Chunk240.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk240_component0 : compactSamplesD7Chunk240.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk240_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk240_component0_neg)

theorem compactSamplesD7Chunk240_component1_pos : compactSamplesD7Chunk240.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk240_component1_neg : compactSamplesD7Chunk240.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk240_component1 : compactSamplesD7Chunk240.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk240_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk240_component1_neg)

theorem compactSamplesD7Chunk240_component2_pos : compactSamplesD7Chunk240.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk240_component2_neg : compactSamplesD7Chunk240.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk240_component2 : compactSamplesD7Chunk240.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk240_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk240_component2_neg)

theorem compactSamplesD7Chunk240_component3_pos : compactSamplesD7Chunk240.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk240_component3_neg : compactSamplesD7Chunk240.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk240_component3 : compactSamplesD7Chunk240.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk240_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk240_component3_neg)

theorem compactSamplesD7Chunk240_checked : compactSamplesD7Chunk240.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk240_component0 compactSamplesD7Chunk240_component1 compactSamplesD7Chunk240_component2 compactSamplesD7Chunk240_component3

end Goldbach.DS6.Finite
