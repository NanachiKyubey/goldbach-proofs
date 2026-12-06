import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk237 : List (CompactSampleData 7) := [
  ⟨⟨![5679, 5716, 5901, 5975, 6086, 6866, 6977], 12⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25675555552, 25853333242⟩, ⟨24833333330, 24700000000⟩, ⟨24800000000, 24078849330⟩⟩⟩]

theorem compactSamplesD7Chunk237_component0_pos : compactSamplesD7Chunk237.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk237_component0_neg : compactSamplesD7Chunk237.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk237_component0 : compactSamplesD7Chunk237.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk237_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk237_component0_neg)

theorem compactSamplesD7Chunk237_component1_pos : compactSamplesD7Chunk237.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk237_component1_neg : compactSamplesD7Chunk237.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk237_component1 : compactSamplesD7Chunk237.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk237_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk237_component1_neg)

theorem compactSamplesD7Chunk237_component2_pos : compactSamplesD7Chunk237.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk237_component2_neg : compactSamplesD7Chunk237.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk237_component2 : compactSamplesD7Chunk237.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk237_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk237_component2_neg)

theorem compactSamplesD7Chunk237_component3_pos : compactSamplesD7Chunk237.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk237_component3_neg : compactSamplesD7Chunk237.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk237_component3 : compactSamplesD7Chunk237.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk237_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk237_component3_neg)

theorem compactSamplesD7Chunk237_checked : compactSamplesD7Chunk237.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk237_component0 compactSamplesD7Chunk237_component1 compactSamplesD7Chunk237_component2 compactSamplesD7Chunk237_component3

def compactSamplesD7Chunk238 : List (CompactSampleData 7) := [
  ⟨⟨![4677, 4714, 4973, 5047, 5084, 5734, 5771], 10⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25706666664, 25853333242⟩, ⟨24833333330, 24680000000⟩, ⟨24800000000, 24073889014⟩⟩⟩]

theorem compactSamplesD7Chunk238_component0_pos : compactSamplesD7Chunk238.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk238_component0_neg : compactSamplesD7Chunk238.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk238_component0 : compactSamplesD7Chunk238.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk238_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk238_component0_neg)

theorem compactSamplesD7Chunk238_component1_pos : compactSamplesD7Chunk238.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk238_component1_neg : compactSamplesD7Chunk238.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk238_component1 : compactSamplesD7Chunk238.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk238_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk238_component1_neg)

theorem compactSamplesD7Chunk238_component2_pos : compactSamplesD7Chunk238.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk238_component2_neg : compactSamplesD7Chunk238.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk238_component2 : compactSamplesD7Chunk238.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk238_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk238_component2_neg)

theorem compactSamplesD7Chunk238_component3_pos : compactSamplesD7Chunk238.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk238_component3_neg : compactSamplesD7Chunk238.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk238_component3 : compactSamplesD7Chunk238.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk238_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk238_component3_neg)

theorem compactSamplesD7Chunk238_checked : compactSamplesD7Chunk238.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk238_component0 compactSamplesD7Chunk238_component1 compactSamplesD7Chunk238_component2 compactSamplesD7Chunk238_component3

end Goldbach.DS6.Finite
