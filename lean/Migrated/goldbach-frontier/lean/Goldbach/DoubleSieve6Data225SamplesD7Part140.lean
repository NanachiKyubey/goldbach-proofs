import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk279 : List (CompactSampleData 7) := [
  ⟨⟨![7572, 7646, 7720, 7794, 7905, 9130, 9833], 16⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25800000000, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24059008066⟩⟩⟩]

theorem compactSamplesD7Chunk279_component0_pos : compactSamplesD7Chunk279.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk279_component0_neg : compactSamplesD7Chunk279.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk279_component0 : compactSamplesD7Chunk279.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk279_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk279_component0_neg)

theorem compactSamplesD7Chunk279_component1_pos : compactSamplesD7Chunk279.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk279_component1_neg : compactSamplesD7Chunk279.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk279_component1 : compactSamplesD7Chunk279.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk279_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk279_component1_neg)

theorem compactSamplesD7Chunk279_component2_pos : compactSamplesD7Chunk279.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk279_component2_neg : compactSamplesD7Chunk279.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk279_component2 : compactSamplesD7Chunk279.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk279_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk279_component2_neg)

theorem compactSamplesD7Chunk279_component3_pos : compactSamplesD7Chunk279.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk279_component3_neg : compactSamplesD7Chunk279.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk279_component3 : compactSamplesD7Chunk279.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk279_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk279_component3_neg)

theorem compactSamplesD7Chunk279_checked : compactSamplesD7Chunk279.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk279_component0 compactSamplesD7Chunk279_component1 compactSamplesD7Chunk279_component2 compactSamplesD7Chunk279_component3

def compactSamplesD7Chunk280 : List (CompactSampleData 7) := [
  ⟨⟨![8073, 8147, 8184, 8258, 8369, 9696, 10473], 17⟩, ⟨⟨24950000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24640000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

theorem compactSamplesD7Chunk280_component0_pos : compactSamplesD7Chunk280.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk280_component0_neg : compactSamplesD7Chunk280.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk280_component0 : compactSamplesD7Chunk280.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk280_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk280_component0_neg)

theorem compactSamplesD7Chunk280_component1_pos : compactSamplesD7Chunk280.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk280_component1_neg : compactSamplesD7Chunk280.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk280_component1 : compactSamplesD7Chunk280.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk280_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk280_component1_neg)

theorem compactSamplesD7Chunk280_component2_pos : compactSamplesD7Chunk280.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk280_component2_neg : compactSamplesD7Chunk280.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk280_component2 : compactSamplesD7Chunk280.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk280_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk280_component2_neg)

theorem compactSamplesD7Chunk280_component3_pos : compactSamplesD7Chunk280.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk280_component3_neg : compactSamplesD7Chunk280.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk280_component3 : compactSamplesD7Chunk280.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk280_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk280_component3_neg)

theorem compactSamplesD7Chunk280_checked : compactSamplesD7Chunk280.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk280_component0 compactSamplesD7Chunk280_component1 compactSamplesD7Chunk280_component2 compactSamplesD7Chunk280_component3

end Goldbach.DS6.Finite
