import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk259 : List (CompactSampleData 7) := [
  ⟨⟨![6180, 6254, 6291, 6365, 6809, 7432, 7469], 13⟩, ⟨⟨24910000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24640000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

theorem compactSamplesD7Chunk259_component0_pos : compactSamplesD7Chunk259.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk259_component0_neg : compactSamplesD7Chunk259.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk259_component0 : compactSamplesD7Chunk259.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk259_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk259_component0_neg)

theorem compactSamplesD7Chunk259_component1_pos : compactSamplesD7Chunk259.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk259_component1_neg : compactSamplesD7Chunk259.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk259_component1 : compactSamplesD7Chunk259.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk259_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk259_component1_neg)

theorem compactSamplesD7Chunk259_component2_pos : compactSamplesD7Chunk259.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk259_component2_neg : compactSamplesD7Chunk259.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk259_component2 : compactSamplesD7Chunk259.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk259_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk259_component2_neg)

theorem compactSamplesD7Chunk259_component3_pos : compactSamplesD7Chunk259.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk259_component3_neg : compactSamplesD7Chunk259.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk259_component3 : compactSamplesD7Chunk259.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk259_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk259_component3_neg)

theorem compactSamplesD7Chunk259_checked : compactSamplesD7Chunk259.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk259_component0 compactSamplesD7Chunk259_component1 compactSamplesD7Chunk259_component2 compactSamplesD7Chunk259_component3

def compactSamplesD7Chunk260 : List (CompactSampleData 7) := [
  ⟨⟨![11469, 11506, 11543, 11839, 11950, 13658, 14435], 24⟩, ⟨⟨24870000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24660000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk260_component0_pos : compactSamplesD7Chunk260.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk260_component0_neg : compactSamplesD7Chunk260.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk260_component0 : compactSamplesD7Chunk260.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk260_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk260_component0_neg)

theorem compactSamplesD7Chunk260_component1_pos : compactSamplesD7Chunk260.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk260_component1_neg : compactSamplesD7Chunk260.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk260_component1 : compactSamplesD7Chunk260.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk260_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk260_component1_neg)

theorem compactSamplesD7Chunk260_component2_pos : compactSamplesD7Chunk260.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk260_component2_neg : compactSamplesD7Chunk260.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk260_component2 : compactSamplesD7Chunk260.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk260_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk260_component2_neg)

theorem compactSamplesD7Chunk260_component3_pos : compactSamplesD7Chunk260.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk260_component3_neg : compactSamplesD7Chunk260.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk260_component3 : compactSamplesD7Chunk260.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk260_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk260_component3_neg)

theorem compactSamplesD7Chunk260_checked : compactSamplesD7Chunk260.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk260_component0 compactSamplesD7Chunk260_component1 compactSamplesD7Chunk260_component2 compactSamplesD7Chunk260_component3

end Goldbach.DS6.Finite
