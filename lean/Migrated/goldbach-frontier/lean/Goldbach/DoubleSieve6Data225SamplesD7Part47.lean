import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk093 : List (CompactSampleData 7) := [
  ⟨⟨![26795, 26862, 27135, 27505, 28860, 29813, 31030], 55⟩, ⟨⟨34350000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34500000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk093_component0_pos : compactSamplesD7Chunk093.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk093_component0_neg : compactSamplesD7Chunk093.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk093_component0 : compactSamplesD7Chunk093.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk093_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk093_component0_neg)

theorem compactSamplesD7Chunk093_component1_pos : compactSamplesD7Chunk093.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk093_component1_neg : compactSamplesD7Chunk093.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk093_component1 : compactSamplesD7Chunk093.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk093_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk093_component1_neg)

theorem compactSamplesD7Chunk093_component2_pos : compactSamplesD7Chunk093.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk093_component2_neg : compactSamplesD7Chunk093.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk093_component2 : compactSamplesD7Chunk093.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk093_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk093_component2_neg)

theorem compactSamplesD7Chunk093_component3_pos : compactSamplesD7Chunk093.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk093_component3_neg : compactSamplesD7Chunk093.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk093_component3 : compactSamplesD7Chunk093.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk093_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk093_component3_neg)

theorem compactSamplesD7Chunk093_checked : compactSamplesD7Chunk093.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk093_component0 compactSamplesD7Chunk093_component1 compactSamplesD7Chunk093_component2 compactSamplesD7Chunk093_component3

def compactSamplesD7Chunk094 : List (CompactSampleData 7) := [
  ⟨⟨![26682, 26777, 27055, 27651, 28964, 29855, 31016], 55⟩, ⟨⟨34390000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34470000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk094_component0_pos : compactSamplesD7Chunk094.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk094_component0_neg : compactSamplesD7Chunk094.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk094_component0 : compactSamplesD7Chunk094.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk094_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk094_component0_neg)

theorem compactSamplesD7Chunk094_component1_pos : compactSamplesD7Chunk094.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk094_component1_neg : compactSamplesD7Chunk094.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk094_component1 : compactSamplesD7Chunk094.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk094_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk094_component1_neg)

theorem compactSamplesD7Chunk094_component2_pos : compactSamplesD7Chunk094.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk094_component2_neg : compactSamplesD7Chunk094.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk094_component2 : compactSamplesD7Chunk094.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk094_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk094_component2_neg)

theorem compactSamplesD7Chunk094_component3_pos : compactSamplesD7Chunk094.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk094_component3_neg : compactSamplesD7Chunk094.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk094_component3 : compactSamplesD7Chunk094.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk094_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk094_component3_neg)

theorem compactSamplesD7Chunk094_checked : compactSamplesD7Chunk094.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk094_component0 compactSamplesD7Chunk094_component1 compactSamplesD7Chunk094_component2 compactSamplesD7Chunk094_component3

end Goldbach.DS6.Finite
