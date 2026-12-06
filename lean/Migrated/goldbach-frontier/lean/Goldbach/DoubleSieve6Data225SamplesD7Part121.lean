import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk241 : List (CompactSampleData 7) := [
  ⟨⟨![7108, 7219, 7330, 7404, 7663, 8564, 8712], 15⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

theorem compactSamplesD7Chunk241_component0_pos : compactSamplesD7Chunk241.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk241_component0_neg : compactSamplesD7Chunk241.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk241_component0 : compactSamplesD7Chunk241.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk241_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk241_component0_neg)

theorem compactSamplesD7Chunk241_component1_pos : compactSamplesD7Chunk241.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk241_component1_neg : compactSamplesD7Chunk241.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk241_component1 : compactSamplesD7Chunk241.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk241_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk241_component1_neg)

theorem compactSamplesD7Chunk241_component2_pos : compactSamplesD7Chunk241.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk241_component2_neg : compactSamplesD7Chunk241.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk241_component2 : compactSamplesD7Chunk241.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk241_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk241_component2_neg)

theorem compactSamplesD7Chunk241_component3_pos : compactSamplesD7Chunk241.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk241_component3_neg : compactSamplesD7Chunk241.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk241_component3 : compactSamplesD7Chunk241.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk241_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk241_component3_neg)

theorem compactSamplesD7Chunk241_checked : compactSamplesD7Chunk241.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk241_component0 compactSamplesD7Chunk241_component1 compactSamplesD7Chunk241_component2 compactSamplesD7Chunk241_component3

def compactSamplesD7Chunk242 : List (CompactSampleData 7) := [
  ⟨⟨![7609, 7720, 7831, 7868, 8016, 9130, 9426], 16⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

theorem compactSamplesD7Chunk242_component0_pos : compactSamplesD7Chunk242.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk242_component0_neg : compactSamplesD7Chunk242.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk242_component0 : compactSamplesD7Chunk242.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk242_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk242_component0_neg)

theorem compactSamplesD7Chunk242_component1_pos : compactSamplesD7Chunk242.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk242_component1_neg : compactSamplesD7Chunk242.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk242_component1 : compactSamplesD7Chunk242.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk242_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk242_component1_neg)

theorem compactSamplesD7Chunk242_component2_pos : compactSamplesD7Chunk242.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk242_component2_neg : compactSamplesD7Chunk242.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk242_component2 : compactSamplesD7Chunk242.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk242_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk242_component2_neg)

theorem compactSamplesD7Chunk242_component3_pos : compactSamplesD7Chunk242.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk242_component3_neg : compactSamplesD7Chunk242.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk242_component3 : compactSamplesD7Chunk242.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk242_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk242_component3_neg)

theorem compactSamplesD7Chunk242_checked : compactSamplesD7Chunk242.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk242_component0 compactSamplesD7Chunk242_component1 compactSamplesD7Chunk242_component2 compactSamplesD7Chunk242_component3

end Goldbach.DS6.Finite
