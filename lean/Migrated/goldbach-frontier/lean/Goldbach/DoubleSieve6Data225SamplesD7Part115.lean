import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk229 : List (CompactSampleData 7) := [
  ⟨⟨![8759, 8796, 8833, 8870, 8944, 10262, 10336], 18⟩, ⟨⟨24590000000, 24890000000⟩, ⟨25519999992, 25853333242⟩, ⟨24833333330, 24800000000⟩, ⟨24800000000, 24103650910⟩⟩⟩]

theorem compactSamplesD7Chunk229_component0_pos : compactSamplesD7Chunk229.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk229_component0_neg : compactSamplesD7Chunk229.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk229_component0 : compactSamplesD7Chunk229.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk229_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk229_component0_neg)

theorem compactSamplesD7Chunk229_component1_pos : compactSamplesD7Chunk229.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk229_component1_neg : compactSamplesD7Chunk229.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk229_component1 : compactSamplesD7Chunk229.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk229_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk229_component1_neg)

theorem compactSamplesD7Chunk229_component2_pos : compactSamplesD7Chunk229.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk229_component2_neg : compactSamplesD7Chunk229.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk229_component2 : compactSamplesD7Chunk229.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk229_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk229_component2_neg)

theorem compactSamplesD7Chunk229_component3_pos : compactSamplesD7Chunk229.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk229_component3_neg : compactSamplesD7Chunk229.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk229_component3 : compactSamplesD7Chunk229.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk229_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk229_component3_neg)

theorem compactSamplesD7Chunk229_checked : compactSamplesD7Chunk229.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk229_component0 compactSamplesD7Chunk229_component1 compactSamplesD7Chunk229_component2 compactSamplesD7Chunk229_component3

def compactSamplesD7Chunk230 : List (CompactSampleData 7) := [
  ⟨⟨![7256, 7293, 7330, 7404, 7478, 8564, 8675], 15⟩, ⟨⟨24630000000, 24890000000⟩, ⟨25551111104, 25853333242⟩, ⟨24833333330, 24780000000⟩, ⟨24800000000, 24098690594⟩⟩⟩]

theorem compactSamplesD7Chunk230_component0_pos : compactSamplesD7Chunk230.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk230_component0_neg : compactSamplesD7Chunk230.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk230_component0 : compactSamplesD7Chunk230.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk230_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk230_component0_neg)

theorem compactSamplesD7Chunk230_component1_pos : compactSamplesD7Chunk230.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk230_component1_neg : compactSamplesD7Chunk230.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk230_component1 : compactSamplesD7Chunk230.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk230_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk230_component1_neg)

theorem compactSamplesD7Chunk230_component2_pos : compactSamplesD7Chunk230.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk230_component2_neg : compactSamplesD7Chunk230.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk230_component2 : compactSamplesD7Chunk230.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk230_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk230_component2_neg)

theorem compactSamplesD7Chunk230_component3_pos : compactSamplesD7Chunk230.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk230_component3_neg : compactSamplesD7Chunk230.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk230_component3 : compactSamplesD7Chunk230.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk230_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk230_component3_neg)

theorem compactSamplesD7Chunk230_checked : compactSamplesD7Chunk230.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk230_component0 compactSamplesD7Chunk230_component1 compactSamplesD7Chunk230_component2 compactSamplesD7Chunk230_component3

end Goldbach.DS6.Finite
