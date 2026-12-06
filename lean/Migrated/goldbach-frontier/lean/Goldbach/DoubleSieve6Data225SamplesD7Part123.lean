import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk245 : List (CompactSampleData 7) := [
  ⟨⟨![6106, 6291, 6328, 6402, 6735, 7432, 7506], 13⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk245_component0_pos : compactSamplesD7Chunk245.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk245_component0_neg : compactSamplesD7Chunk245.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk245_component0 : compactSamplesD7Chunk245.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk245_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk245_component0_neg)

theorem compactSamplesD7Chunk245_component1_pos : compactSamplesD7Chunk245.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk245_component1_neg : compactSamplesD7Chunk245.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk245_component1 : compactSamplesD7Chunk245.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk245_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk245_component1_neg)

theorem compactSamplesD7Chunk245_component2_pos : compactSamplesD7Chunk245.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk245_component2_neg : compactSamplesD7Chunk245.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk245_component2 : compactSamplesD7Chunk245.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk245_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk245_component2_neg)

theorem compactSamplesD7Chunk245_component3_pos : compactSamplesD7Chunk245.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk245_component3_neg : compactSamplesD7Chunk245.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk245_component3 : compactSamplesD7Chunk245.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk245_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk245_component3_neg)

theorem compactSamplesD7Chunk245_checked : compactSamplesD7Chunk245.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk245_component0 compactSamplesD7Chunk245_component1 compactSamplesD7Chunk245_component2 compactSamplesD7Chunk245_component3

def compactSamplesD7Chunk246 : List (CompactSampleData 7) := [
  ⟨⟨![6143, 6291, 6328, 6402, 6476, 7432, 7728], 13⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

theorem compactSamplesD7Chunk246_component0_pos : compactSamplesD7Chunk246.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk246_component0_neg : compactSamplesD7Chunk246.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk246_component0 : compactSamplesD7Chunk246.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk246_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk246_component0_neg)

theorem compactSamplesD7Chunk246_component1_pos : compactSamplesD7Chunk246.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk246_component1_neg : compactSamplesD7Chunk246.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk246_component1 : compactSamplesD7Chunk246.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk246_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk246_component1_neg)

theorem compactSamplesD7Chunk246_component2_pos : compactSamplesD7Chunk246.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk246_component2_neg : compactSamplesD7Chunk246.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk246_component2 : compactSamplesD7Chunk246.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk246_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk246_component2_neg)

theorem compactSamplesD7Chunk246_component3_pos : compactSamplesD7Chunk246.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk246_component3_neg : compactSamplesD7Chunk246.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk246_component3 : compactSamplesD7Chunk246.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk246_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk246_component3_neg)

theorem compactSamplesD7Chunk246_checked : compactSamplesD7Chunk246.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk246_component0 compactSamplesD7Chunk246_component1 compactSamplesD7Chunk246_component2 compactSamplesD7Chunk246_component3

end Goldbach.DS6.Finite
