import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk183 : List (CompactSampleData 7) := [
  ⟨⟨![10288, 10804, 10850, 10942, 11618, 12154, 12544], 22⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30746666656, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28874722390⟩⟩⟩]

theorem compactSamplesD7Chunk183_component0_pos : compactSamplesD7Chunk183.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk183_component0_neg : compactSamplesD7Chunk183.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk183_component0 : compactSamplesD7Chunk183.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk183_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk183_component0_neg)

theorem compactSamplesD7Chunk183_component1_pos : compactSamplesD7Chunk183.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk183_component1_neg : compactSamplesD7Chunk183.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk183_component1 : compactSamplesD7Chunk183.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk183_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk183_component1_neg)

theorem compactSamplesD7Chunk183_component2_pos : compactSamplesD7Chunk183.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk183_component2_neg : compactSamplesD7Chunk183.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk183_component2 : compactSamplesD7Chunk183.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk183_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk183_component2_neg)

theorem compactSamplesD7Chunk183_component3_pos : compactSamplesD7Chunk183.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk183_component3_neg : compactSamplesD7Chunk183.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk183_component3 : compactSamplesD7Chunk183.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk183_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk183_component3_neg)

theorem compactSamplesD7Chunk183_checked : compactSamplesD7Chunk183.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk183_component0 compactSamplesD7Chunk183_component1 compactSamplesD7Chunk183_component2 compactSamplesD7Chunk183_component3

def compactSamplesD7Chunk184 : List (CompactSampleData 7) := [
  ⟨⟨![19064, 19597, 19843, 20203, 20491, 21738, 23064], 40⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

theorem compactSamplesD7Chunk184_component0_pos : compactSamplesD7Chunk184.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk184_component0_neg : compactSamplesD7Chunk184.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk184_component0 : compactSamplesD7Chunk184.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk184_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk184_component0_neg)

theorem compactSamplesD7Chunk184_component1_pos : compactSamplesD7Chunk184.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk184_component1_neg : compactSamplesD7Chunk184.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk184_component1 : compactSamplesD7Chunk184.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk184_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk184_component1_neg)

theorem compactSamplesD7Chunk184_component2_pos : compactSamplesD7Chunk184.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk184_component2_neg : compactSamplesD7Chunk184.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk184_component2 : compactSamplesD7Chunk184.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk184_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk184_component2_neg)

theorem compactSamplesD7Chunk184_component3_pos : compactSamplesD7Chunk184.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk184_component3_neg : compactSamplesD7Chunk184.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk184_component3 : compactSamplesD7Chunk184.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk184_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk184_component3_neg)

theorem compactSamplesD7Chunk184_checked : compactSamplesD7Chunk184.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk184_component0 compactSamplesD7Chunk184_component1 compactSamplesD7Chunk184_component2 compactSamplesD7Chunk184_component3

end Goldbach.DS6.Finite
