import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk249 : List (CompactSampleData 7) := [
  ⟨⟨![13900, 13974, 14085, 14196, 14677, 16488, 17080], 29⟩, ⟨⟨24750000000, 24890000000⟩, ⟨25644444440, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24083809646⟩⟩⟩]

theorem compactSamplesD7Chunk249_component0_pos : compactSamplesD7Chunk249.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk249_component0_neg : compactSamplesD7Chunk249.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk249_component0 : compactSamplesD7Chunk249.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk249_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk249_component0_neg)

theorem compactSamplesD7Chunk249_component1_pos : compactSamplesD7Chunk249.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk249_component1_neg : compactSamplesD7Chunk249.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk249_component1 : compactSamplesD7Chunk249.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk249_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk249_component1_neg)

theorem compactSamplesD7Chunk249_component2_pos : compactSamplesD7Chunk249.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk249_component2_neg : compactSamplesD7Chunk249.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk249_component2 : compactSamplesD7Chunk249.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk249_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk249_component2_neg)

theorem compactSamplesD7Chunk249_component3_pos : compactSamplesD7Chunk249.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk249_component3_neg : compactSamplesD7Chunk249.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk249_component3 : compactSamplesD7Chunk249.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk249_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk249_component3_neg)

theorem compactSamplesD7Chunk249_checked : compactSamplesD7Chunk249.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk249_component0 compactSamplesD7Chunk249_component1 compactSamplesD7Chunk249_component2 compactSamplesD7Chunk249_component3

def compactSamplesD7Chunk250 : List (CompactSampleData 7) := [
  ⟨⟨![11933, 12007, 12118, 12303, 12747, 14224, 14668], 25⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

theorem compactSamplesD7Chunk250_component0_pos : compactSamplesD7Chunk250.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk250_component0_neg : compactSamplesD7Chunk250.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk250_component0 : compactSamplesD7Chunk250.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk250_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk250_component0_neg)

theorem compactSamplesD7Chunk250_component1_pos : compactSamplesD7Chunk250.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk250_component1_neg : compactSamplesD7Chunk250.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk250_component1 : compactSamplesD7Chunk250.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk250_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk250_component1_neg)

theorem compactSamplesD7Chunk250_component2_pos : compactSamplesD7Chunk250.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk250_component2_neg : compactSamplesD7Chunk250.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk250_component2 : compactSamplesD7Chunk250.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk250_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk250_component2_neg)

theorem compactSamplesD7Chunk250_component3_pos : compactSamplesD7Chunk250.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk250_component3_neg : compactSamplesD7Chunk250.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk250_component3 : compactSamplesD7Chunk250.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk250_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk250_component3_neg)

theorem compactSamplesD7Chunk250_checked : compactSamplesD7Chunk250.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk250_component0 compactSamplesD7Chunk250_component1 compactSamplesD7Chunk250_component2 compactSamplesD7Chunk250_component3

end Goldbach.DS6.Finite
