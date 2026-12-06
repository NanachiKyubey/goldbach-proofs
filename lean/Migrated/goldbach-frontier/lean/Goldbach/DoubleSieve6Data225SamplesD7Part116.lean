import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk231 : List (CompactSampleData 7) := [
  ⟨⟨![6254, 6291, 6328, 6476, 6550, 7432, 7469], 13⟩, ⟨⟨24670000000, 24890000000⟩, ⟨25582222216, 25853333242⟩, ⟨24833333330, 24760000000⟩, ⟨24800000000, 24093730278⟩⟩⟩]

theorem compactSamplesD7Chunk231_component0_pos : compactSamplesD7Chunk231.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk231_component0_neg : compactSamplesD7Chunk231.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk231_component0 : compactSamplesD7Chunk231.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk231_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk231_component0_neg)

theorem compactSamplesD7Chunk231_component1_pos : compactSamplesD7Chunk231.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk231_component1_neg : compactSamplesD7Chunk231.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk231_component1 : compactSamplesD7Chunk231.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk231_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk231_component1_neg)

theorem compactSamplesD7Chunk231_component2_pos : compactSamplesD7Chunk231.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk231_component2_neg : compactSamplesD7Chunk231.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk231_component2 : compactSamplesD7Chunk231.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk231_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk231_component2_neg)

theorem compactSamplesD7Chunk231_component3_pos : compactSamplesD7Chunk231.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk231_component3_neg : compactSamplesD7Chunk231.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk231_component3 : compactSamplesD7Chunk231.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk231_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk231_component3_neg)

theorem compactSamplesD7Chunk231_checked : compactSamplesD7Chunk231.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk231_component0 compactSamplesD7Chunk231_component1 compactSamplesD7Chunk231_component2 compactSamplesD7Chunk231_component3

def compactSamplesD7Chunk232 : List (CompactSampleData 7) := [
  ⟨⟨![8184, 8221, 8332, 8369, 8517, 9696, 9881], 17⟩, ⟨⟨24670000000, 24890000000⟩, ⟨25582222216, 25853333242⟩, ⟨24833333330, 24760000000⟩, ⟨24800000000, 24093730278⟩⟩⟩]

theorem compactSamplesD7Chunk232_component0_pos : compactSamplesD7Chunk232.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk232_component0_neg : compactSamplesD7Chunk232.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk232_component0 : compactSamplesD7Chunk232.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk232_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk232_component0_neg)

theorem compactSamplesD7Chunk232_component1_pos : compactSamplesD7Chunk232.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk232_component1_neg : compactSamplesD7Chunk232.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk232_component1 : compactSamplesD7Chunk232.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk232_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk232_component1_neg)

theorem compactSamplesD7Chunk232_component2_pos : compactSamplesD7Chunk232.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk232_component2_neg : compactSamplesD7Chunk232.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk232_component2 : compactSamplesD7Chunk232.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk232_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk232_component2_neg)

theorem compactSamplesD7Chunk232_component3_pos : compactSamplesD7Chunk232.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk232_component3_neg : compactSamplesD7Chunk232.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk232_component3 : compactSamplesD7Chunk232.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk232_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk232_component3_neg)

theorem compactSamplesD7Chunk232_checked : compactSamplesD7Chunk232.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk232_component0 compactSamplesD7Chunk232_component1 compactSamplesD7Chunk232_component2 compactSamplesD7Chunk232_component3

end Goldbach.DS6.Finite
