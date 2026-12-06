import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk205 : List (CompactSampleData 7) := [
  ⟨⟨![17083, 17399, 17649, 17833, 19194, 19697, 20745], 36⟩, ⟨⟨29580000000, 29640000000⟩, ⟨30755555544, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28874206518⟩⟩⟩]

theorem compactSamplesD7Chunk205_component0_pos : compactSamplesD7Chunk205.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk205_component0_neg : compactSamplesD7Chunk205.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk205_component0 : compactSamplesD7Chunk205.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk205_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk205_component0_neg)

theorem compactSamplesD7Chunk205_component1_pos : compactSamplesD7Chunk205.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk205_component1_neg : compactSamplesD7Chunk205.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk205_component1 : compactSamplesD7Chunk205.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk205_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk205_component1_neg)

theorem compactSamplesD7Chunk205_component2_pos : compactSamplesD7Chunk205.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk205_component2_neg : compactSamplesD7Chunk205.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk205_component2 : compactSamplesD7Chunk205.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk205_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk205_component2_neg)

theorem compactSamplesD7Chunk205_component3_pos : compactSamplesD7Chunk205.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk205_component3_neg : compactSamplesD7Chunk205.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk205_component3 : compactSamplesD7Chunk205.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk205_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk205_component3_neg)

theorem compactSamplesD7Chunk205_checked : compactSamplesD7Chunk205.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk205_component0 compactSamplesD7Chunk205_component1 compactSamplesD7Chunk205_component2 compactSamplesD7Chunk205_component3

def compactSamplesD7Chunk206 : List (CompactSampleData 7) := [
  ⟨⟨![15658, 15908, 16246, 16342, 17225, 18052, 19369], 33⟩, ⟨⟨29540000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29660000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

theorem compactSamplesD7Chunk206_component0_pos : compactSamplesD7Chunk206.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk206_component0_neg : compactSamplesD7Chunk206.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk206_component0 : compactSamplesD7Chunk206.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk206_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk206_component0_neg)

theorem compactSamplesD7Chunk206_component1_pos : compactSamplesD7Chunk206.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk206_component1_neg : compactSamplesD7Chunk206.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk206_component1 : compactSamplesD7Chunk206.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk206_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk206_component1_neg)

theorem compactSamplesD7Chunk206_component2_pos : compactSamplesD7Chunk206.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk206_component2_neg : compactSamplesD7Chunk206.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk206_component2 : compactSamplesD7Chunk206.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk206_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk206_component2_neg)

theorem compactSamplesD7Chunk206_component3_pos : compactSamplesD7Chunk206.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk206_component3_neg : compactSamplesD7Chunk206.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk206_component3 : compactSamplesD7Chunk206.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk206_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk206_component3_neg)

theorem compactSamplesD7Chunk206_checked : compactSamplesD7Chunk206.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk206_component0 compactSamplesD7Chunk206_component1 compactSamplesD7Chunk206_component2 compactSamplesD7Chunk206_component3

end Goldbach.DS6.Finite
