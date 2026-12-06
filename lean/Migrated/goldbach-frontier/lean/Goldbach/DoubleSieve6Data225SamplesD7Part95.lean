import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk189 : List (CompactSampleData 7) := [
  ⟨⟨![20494, 20857, 21227, 21337, 22621, 23631, 24633], 43⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30755555544, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28874206518⟩⟩⟩]

theorem compactSamplesD7Chunk189_component0_pos : compactSamplesD7Chunk189.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk189_component0_neg : compactSamplesD7Chunk189.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk189_component0 : compactSamplesD7Chunk189.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk189_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk189_component0_neg)

theorem compactSamplesD7Chunk189_component1_pos : compactSamplesD7Chunk189.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk189_component1_neg : compactSamplesD7Chunk189.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk189_component1 : compactSamplesD7Chunk189.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk189_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk189_component1_neg)

theorem compactSamplesD7Chunk189_component2_pos : compactSamplesD7Chunk189.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk189_component2_neg : compactSamplesD7Chunk189.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk189_component2 : compactSamplesD7Chunk189.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk189_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk189_component2_neg)

theorem compactSamplesD7Chunk189_component3_pos : compactSamplesD7Chunk189.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk189_component3_neg : compactSamplesD7Chunk189.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk189_component3 : compactSamplesD7Chunk189.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk189_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk189_component3_neg)

theorem compactSamplesD7Chunk189_checked : compactSamplesD7Chunk189.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk189_component0 compactSamplesD7Chunk189_component1 compactSamplesD7Chunk189_component2 compactSamplesD7Chunk189_component3

def compactSamplesD7Chunk190 : List (CompactSampleData 7) := [
  ⟨⟨![30777, 31056, 31649, 31989, 32980, 34979, 36970], 64⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

theorem compactSamplesD7Chunk190_component0_pos : compactSamplesD7Chunk190.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk190_component0_neg : compactSamplesD7Chunk190.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk190_component0 : compactSamplesD7Chunk190.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk190_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk190_component0_neg)

theorem compactSamplesD7Chunk190_component1_pos : compactSamplesD7Chunk190.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk190_component1_neg : compactSamplesD7Chunk190.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk190_component1 : compactSamplesD7Chunk190.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk190_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk190_component1_neg)

theorem compactSamplesD7Chunk190_component2_pos : compactSamplesD7Chunk190.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk190_component2_neg : compactSamplesD7Chunk190.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk190_component2 : compactSamplesD7Chunk190.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk190_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk190_component2_neg)

theorem compactSamplesD7Chunk190_component3_pos : compactSamplesD7Chunk190.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk190_component3_neg : compactSamplesD7Chunk190.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk190_component3 : compactSamplesD7Chunk190.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk190_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk190_component3_neg)

theorem compactSamplesD7Chunk190_checked : compactSamplesD7Chunk190.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk190_component0 compactSamplesD7Chunk190_component1 compactSamplesD7Chunk190_component2 compactSamplesD7Chunk190_component3

end Goldbach.DS6.Finite
