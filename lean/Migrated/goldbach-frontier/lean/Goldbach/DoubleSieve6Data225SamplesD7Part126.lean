import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk251 : List (CompactSampleData 7) := [
  ⟨⟨![9038, 9112, 9260, 9334, 9741, 10828, 11087], 19⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk251_component0_pos : compactSamplesD7Chunk251.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk251_component0_neg : compactSamplesD7Chunk251.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk251_component0 : compactSamplesD7Chunk251.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk251_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk251_component0_neg)

theorem compactSamplesD7Chunk251_component1_pos : compactSamplesD7Chunk251.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk251_component1_neg : compactSamplesD7Chunk251.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk251_component1 : compactSamplesD7Chunk251.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk251_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk251_component1_neg)

theorem compactSamplesD7Chunk251_component2_pos : compactSamplesD7Chunk251.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk251_component2_neg : compactSamplesD7Chunk251.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk251_component2 : compactSamplesD7Chunk251.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk251_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk251_component2_neg)

theorem compactSamplesD7Chunk251_component3_pos : compactSamplesD7Chunk251.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk251_component3_neg : compactSamplesD7Chunk251.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk251_component3 : compactSamplesD7Chunk251.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk251_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk251_component3_neg)

theorem compactSamplesD7Chunk251_checked : compactSamplesD7Chunk251.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk251_component0 compactSamplesD7Chunk251_component1 compactSamplesD7Chunk251_component2 compactSamplesD7Chunk251_component3

def compactSamplesD7Chunk252 : List (CompactSampleData 7) := [
  ⟨⟨![11933, 12007, 12155, 12266, 12599, 14224, 14816], 25⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

theorem compactSamplesD7Chunk252_component0_pos : compactSamplesD7Chunk252.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk252_component0_neg : compactSamplesD7Chunk252.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk252_component0 : compactSamplesD7Chunk252.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk252_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk252_component0_neg)

theorem compactSamplesD7Chunk252_component1_pos : compactSamplesD7Chunk252.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk252_component1_neg : compactSamplesD7Chunk252.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk252_component1 : compactSamplesD7Chunk252.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk252_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk252_component1_neg)

theorem compactSamplesD7Chunk252_component2_pos : compactSamplesD7Chunk252.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk252_component2_neg : compactSamplesD7Chunk252.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk252_component2 : compactSamplesD7Chunk252.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk252_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk252_component2_neg)

theorem compactSamplesD7Chunk252_component3_pos : compactSamplesD7Chunk252.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk252_component3_neg : compactSamplesD7Chunk252.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk252_component3 : compactSamplesD7Chunk252.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk252_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk252_component3_neg)

theorem compactSamplesD7Chunk252_checked : compactSamplesD7Chunk252.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk252_component0 compactSamplesD7Chunk252_component1 compactSamplesD7Chunk252_component2 compactSamplesD7Chunk252_component3

end Goldbach.DS6.Finite
