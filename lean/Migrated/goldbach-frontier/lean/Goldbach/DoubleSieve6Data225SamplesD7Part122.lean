import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk243 : List (CompactSampleData 7) := [
  ⟨⟨![6607, 6718, 6829, 6940, 7088, 7998, 8220], 14⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

theorem compactSamplesD7Chunk243_component0_pos : compactSamplesD7Chunk243.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk243_component0_neg : compactSamplesD7Chunk243.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk243_component0 : compactSamplesD7Chunk243.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk243_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk243_component0_neg)

theorem compactSamplesD7Chunk243_component1_pos : compactSamplesD7Chunk243.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk243_component1_neg : compactSamplesD7Chunk243.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk243_component1 : compactSamplesD7Chunk243.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk243_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk243_component1_neg)

theorem compactSamplesD7Chunk243_component2_pos : compactSamplesD7Chunk243.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk243_component2_neg : compactSamplesD7Chunk243.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk243_component2 : compactSamplesD7Chunk243.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk243_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk243_component2_neg)

theorem compactSamplesD7Chunk243_component3_pos : compactSamplesD7Chunk243.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk243_component3_neg : compactSamplesD7Chunk243.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk243_component3 : compactSamplesD7Chunk243.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk243_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk243_component3_neg)

theorem compactSamplesD7Chunk243_checked : compactSamplesD7Chunk243.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk243_component0 compactSamplesD7Chunk243_component1 compactSamplesD7Chunk243_component2 compactSamplesD7Chunk243_component3

def compactSamplesD7Chunk244 : List (CompactSampleData 7) := [
  ⟨⟨![6106, 6217, 6365, 6439, 6624, 7432, 7617], 13⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk244_component0_pos : compactSamplesD7Chunk244.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk244_component0_neg : compactSamplesD7Chunk244.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk244_component0 : compactSamplesD7Chunk244.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk244_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk244_component0_neg)

theorem compactSamplesD7Chunk244_component1_pos : compactSamplesD7Chunk244.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk244_component1_neg : compactSamplesD7Chunk244.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk244_component1 : compactSamplesD7Chunk244.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk244_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk244_component1_neg)

theorem compactSamplesD7Chunk244_component2_pos : compactSamplesD7Chunk244.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk244_component2_neg : compactSamplesD7Chunk244.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk244_component2 : compactSamplesD7Chunk244.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk244_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk244_component2_neg)

theorem compactSamplesD7Chunk244_component3_pos : compactSamplesD7Chunk244.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk244_component3_neg : compactSamplesD7Chunk244.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk244_component3 : compactSamplesD7Chunk244.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk244_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk244_component3_neg)

theorem compactSamplesD7Chunk244_checked : compactSamplesD7Chunk244.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk244_component0 compactSamplesD7Chunk244_component1 compactSamplesD7Chunk244_component2 compactSamplesD7Chunk244_component3

end Goldbach.DS6.Finite
