import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk117 : List (CompactSampleData 7) := [
  ⟨⟨![9418, 9464, 10346, 10438, 10461, 10507, 11366], 20⟩, ⟨⟨29520000000, 29640000000⟩, ⟨30604444432, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28893531910⟩⟩⟩]

theorem compactSamplesD7Chunk117_component0_pos : compactSamplesD7Chunk117.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk117_component0_neg : compactSamplesD7Chunk117.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk117_component0 : compactSamplesD7Chunk117.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk117_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk117_component0_neg)

theorem compactSamplesD7Chunk117_component1_pos : compactSamplesD7Chunk117.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk117_component1_neg : compactSamplesD7Chunk117.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk117_component1 : compactSamplesD7Chunk117.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk117_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk117_component1_neg)

theorem compactSamplesD7Chunk117_component2_pos : compactSamplesD7Chunk117.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk117_component2_neg : compactSamplesD7Chunk117.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk117_component2 : compactSamplesD7Chunk117.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk117_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk117_component2_neg)

theorem compactSamplesD7Chunk117_component3_pos : compactSamplesD7Chunk117.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk117_component3_neg : compactSamplesD7Chunk117.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk117_component3 : compactSamplesD7Chunk117.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk117_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk117_component3_neg)

theorem compactSamplesD7Chunk117_checked : compactSamplesD7Chunk117.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk117_component0 compactSamplesD7Chunk117_component1 compactSamplesD7Chunk117_component2 compactSamplesD7Chunk117_component3

def compactSamplesD7Chunk118 : List (CompactSampleData 7) := [
  ⟨⟨![8444, 8490, 9339, 9385, 9431, 9477, 10234], 18⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30635555544, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28889087466⟩⟩⟩]

theorem compactSamplesD7Chunk118_component0_pos : compactSamplesD7Chunk118.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk118_component0_neg : compactSamplesD7Chunk118.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk118_component0 : compactSamplesD7Chunk118.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk118_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk118_component0_neg)

theorem compactSamplesD7Chunk118_component1_pos : compactSamplesD7Chunk118.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk118_component1_neg : compactSamplesD7Chunk118.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk118_component1 : compactSamplesD7Chunk118.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk118_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk118_component1_neg)

theorem compactSamplesD7Chunk118_component2_pos : compactSamplesD7Chunk118.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk118_component2_neg : compactSamplesD7Chunk118.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk118_component2 : compactSamplesD7Chunk118.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk118_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk118_component2_neg)

theorem compactSamplesD7Chunk118_component3_pos : compactSamplesD7Chunk118.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk118_component3_neg : compactSamplesD7Chunk118.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk118_component3 : compactSamplesD7Chunk118.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk118_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk118_component3_neg)

theorem compactSamplesD7Chunk118_checked : compactSamplesD7Chunk118.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk118_component0 compactSamplesD7Chunk118_component1 compactSamplesD7Chunk118_component2 compactSamplesD7Chunk118_component3

end Goldbach.DS6.Finite
