import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk273 : List (CompactSampleData 7) := [
  ⟨⟨![6570, 6681, 6718, 6903, 7125, 7998, 8405], 14⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk273_component0_pos : compactSamplesD7Chunk273.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk273_component0_neg : compactSamplesD7Chunk273.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk273_component0 : compactSamplesD7Chunk273.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk273_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk273_component0_neg)

theorem compactSamplesD7Chunk273_component1_pos : compactSamplesD7Chunk273.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk273_component1_neg : compactSamplesD7Chunk273.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk273_component1 : compactSamplesD7Chunk273.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk273_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk273_component1_neg)

theorem compactSamplesD7Chunk273_component2_pos : compactSamplesD7Chunk273.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk273_component2_neg : compactSamplesD7Chunk273.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk273_component2 : compactSamplesD7Chunk273.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk273_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk273_component2_neg)

theorem compactSamplesD7Chunk273_component3_pos : compactSamplesD7Chunk273.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk273_component3_neg : compactSamplesD7Chunk273.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk273_component3 : compactSamplesD7Chunk273.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk273_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk273_component3_neg)

theorem compactSamplesD7Chunk273_checked : compactSamplesD7Chunk273.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk273_component0 compactSamplesD7Chunk273_component1 compactSamplesD7Chunk273_component2 compactSamplesD7Chunk273_component3

def compactSamplesD7Chunk274 : List (CompactSampleData 7) := [
  ⟨⟨![6069, 6254, 6291, 6328, 6513, 7432, 7913], 13⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk274_component0_pos : compactSamplesD7Chunk274.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk274_component0_neg : compactSamplesD7Chunk274.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk274_component0 : compactSamplesD7Chunk274.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk274_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk274_component0_neg)

theorem compactSamplesD7Chunk274_component1_pos : compactSamplesD7Chunk274.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk274_component1_neg : compactSamplesD7Chunk274.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk274_component1 : compactSamplesD7Chunk274.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk274_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk274_component1_neg)

theorem compactSamplesD7Chunk274_component2_pos : compactSamplesD7Chunk274.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk274_component2_neg : compactSamplesD7Chunk274.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk274_component2 : compactSamplesD7Chunk274.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk274_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk274_component2_neg)

theorem compactSamplesD7Chunk274_component3_pos : compactSamplesD7Chunk274.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk274_component3_neg : compactSamplesD7Chunk274.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk274_component3 : compactSamplesD7Chunk274.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk274_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk274_component3_neg)

theorem compactSamplesD7Chunk274_checked : compactSamplesD7Chunk274.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk274_component0 compactSamplesD7Chunk274_component1 compactSamplesD7Chunk274_component2 compactSamplesD7Chunk274_component3

end Goldbach.DS6.Finite
