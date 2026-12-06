import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk233 : List (CompactSampleData 7) := [
  ⟨⟨![7182, 7219, 7330, 7441, 7589, 8564, 8675], 15⟩, ⟨⟨24710000000, 24890000000⟩, ⟨25613333328, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24088769962⟩⟩⟩]

theorem compactSamplesD7Chunk233_component0_pos : compactSamplesD7Chunk233.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk233_component0_neg : compactSamplesD7Chunk233.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk233_component0 : compactSamplesD7Chunk233.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk233_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk233_component0_neg)

theorem compactSamplesD7Chunk233_component1_pos : compactSamplesD7Chunk233.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk233_component1_neg : compactSamplesD7Chunk233.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk233_component1 : compactSamplesD7Chunk233.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk233_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk233_component1_neg)

theorem compactSamplesD7Chunk233_component2_pos : compactSamplesD7Chunk233.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk233_component2_neg : compactSamplesD7Chunk233.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk233_component2 : compactSamplesD7Chunk233.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk233_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk233_component2_neg)

theorem compactSamplesD7Chunk233_component3_pos : compactSamplesD7Chunk233.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk233_component3_neg : compactSamplesD7Chunk233.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk233_component3 : compactSamplesD7Chunk233.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk233_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk233_component3_neg)

theorem compactSamplesD7Chunk233_checked : compactSamplesD7Chunk233.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk233_component0 compactSamplesD7Chunk233_component1 compactSamplesD7Chunk233_component2 compactSamplesD7Chunk233_component3

def compactSamplesD7Chunk234 : List (CompactSampleData 7) := [
  ⟨⟨![6681, 6718, 6866, 6940, 7125, 7998, 8072], 14⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

theorem compactSamplesD7Chunk234_component0_pos : compactSamplesD7Chunk234.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk234_component0_neg : compactSamplesD7Chunk234.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk234_component0 : compactSamplesD7Chunk234.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk234_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk234_component0_neg)

theorem compactSamplesD7Chunk234_component1_pos : compactSamplesD7Chunk234.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk234_component1_neg : compactSamplesD7Chunk234.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk234_component1 : compactSamplesD7Chunk234.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk234_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk234_component1_neg)

theorem compactSamplesD7Chunk234_component2_pos : compactSamplesD7Chunk234.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk234_component2_neg : compactSamplesD7Chunk234.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk234_component2 : compactSamplesD7Chunk234.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk234_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk234_component2_neg)

theorem compactSamplesD7Chunk234_component3_pos : compactSamplesD7Chunk234.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk234_component3_neg : compactSamplesD7Chunk234.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk234_component3 : compactSamplesD7Chunk234.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk234_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk234_component3_neg)

theorem compactSamplesD7Chunk234_checked : compactSamplesD7Chunk234.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk234_component0 compactSamplesD7Chunk234_component1 compactSamplesD7Chunk234_component2 compactSamplesD7Chunk234_component3

end Goldbach.DS6.Finite
