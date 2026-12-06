import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk263 : List (CompactSampleData 7) := [
  ⟨⟨![8574, 8648, 8722, 8796, 8833, 10262, 10965], 18⟩, ⟨⟨24950000000, 24890000000⟩, ⟨25800000000, 25853333242⟩, ⟨24833333330, 24620000000⟩, ⟨24800000000, 24059008066⟩⟩⟩]

theorem compactSamplesD7Chunk263_component0_pos : compactSamplesD7Chunk263.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk263_component0_neg : compactSamplesD7Chunk263.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk263_component0 : compactSamplesD7Chunk263.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk263_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk263_component0_neg)

theorem compactSamplesD7Chunk263_component1_pos : compactSamplesD7Chunk263.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk263_component1_neg : compactSamplesD7Chunk263.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk263_component1 : compactSamplesD7Chunk263.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk263_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk263_component1_neg)

theorem compactSamplesD7Chunk263_component2_pos : compactSamplesD7Chunk263.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk263_component2_neg : compactSamplesD7Chunk263.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk263_component2 : compactSamplesD7Chunk263.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk263_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk263_component2_neg)

theorem compactSamplesD7Chunk263_component3_pos : compactSamplesD7Chunk263.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk263_component3_neg : compactSamplesD7Chunk263.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk263_component3 : compactSamplesD7Chunk263.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk263_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk263_component3_neg)

theorem compactSamplesD7Chunk263_checked : compactSamplesD7Chunk263.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk263_component0 compactSamplesD7Chunk263_component1 compactSamplesD7Chunk263_component2 compactSamplesD7Chunk263_component3

def compactSamplesD7Chunk264 : List (CompactSampleData 7) := [
  ⟨⟨![9075, 9149, 9186, 9260, 9297, 10828, 11605], 19⟩, ⟨⟨24990000000, 24890000000⟩, ⟨25831111112, 25853333242⟩, ⟨24833333330, 24600000000⟩, ⟨24800000000, 24054047750⟩⟩⟩]

theorem compactSamplesD7Chunk264_component0_pos : compactSamplesD7Chunk264.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk264_component0_neg : compactSamplesD7Chunk264.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk264_component0 : compactSamplesD7Chunk264.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk264_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk264_component0_neg)

theorem compactSamplesD7Chunk264_component1_pos : compactSamplesD7Chunk264.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk264_component1_neg : compactSamplesD7Chunk264.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk264_component1 : compactSamplesD7Chunk264.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk264_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk264_component1_neg)

theorem compactSamplesD7Chunk264_component2_pos : compactSamplesD7Chunk264.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk264_component2_neg : compactSamplesD7Chunk264.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk264_component2 : compactSamplesD7Chunk264.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk264_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk264_component2_neg)

theorem compactSamplesD7Chunk264_component3_pos : compactSamplesD7Chunk264.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk264_component3_neg : compactSamplesD7Chunk264.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk264_component3 : compactSamplesD7Chunk264.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk264_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk264_component3_neg)

theorem compactSamplesD7Chunk264_checked : compactSamplesD7Chunk264.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk264_component0 compactSamplesD7Chunk264_component1 compactSamplesD7Chunk264_component2 compactSamplesD7Chunk264_component3

end Goldbach.DS6.Finite
