import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk073 : List (CompactSampleData 7) := [
  ⟨⟨![18212, 18302, 18370, 18454, 18622, 20480, 20760], 37⟩, ⟨⟨34190000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34620000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

theorem compactSamplesD7Chunk073_component0_pos : compactSamplesD7Chunk073.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk073_component0_neg : compactSamplesD7Chunk073.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk073_component0 : compactSamplesD7Chunk073.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk073_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk073_component0_neg)

theorem compactSamplesD7Chunk073_component1_pos : compactSamplesD7Chunk073.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk073_component1_neg : compactSamplesD7Chunk073.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk073_component1 : compactSamplesD7Chunk073.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk073_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk073_component1_neg)

theorem compactSamplesD7Chunk073_component2_pos : compactSamplesD7Chunk073.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk073_component2_neg : compactSamplesD7Chunk073.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk073_component2 : compactSamplesD7Chunk073.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk073_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk073_component2_neg)

theorem compactSamplesD7Chunk073_component3_pos : compactSamplesD7Chunk073.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk073_component3_neg : compactSamplesD7Chunk073.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk073_component3 : compactSamplesD7Chunk073.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk073_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk073_component3_neg)

theorem compactSamplesD7Chunk073_checked : compactSamplesD7Chunk073.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk073_component0 compactSamplesD7Chunk073_component1 compactSamplesD7Chunk073_component2 compactSamplesD7Chunk073_component3

def compactSamplesD7Chunk074 : List (CompactSampleData 7) := [
  ⟨⟨![16134, 16224, 16292, 16644, 16812, 18138, 18556], 33⟩, ⟨⟨34230000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34590000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

theorem compactSamplesD7Chunk074_component0_pos : compactSamplesD7Chunk074.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk074_component0_neg : compactSamplesD7Chunk074.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk074_component0 : compactSamplesD7Chunk074.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk074_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk074_component0_neg)

theorem compactSamplesD7Chunk074_component1_pos : compactSamplesD7Chunk074.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk074_component1_neg : compactSamplesD7Chunk074.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk074_component1 : compactSamplesD7Chunk074.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk074_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk074_component1_neg)

theorem compactSamplesD7Chunk074_component2_pos : compactSamplesD7Chunk074.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk074_component2_neg : compactSamplesD7Chunk074.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk074_component2 : compactSamplesD7Chunk074.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk074_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk074_component2_neg)

theorem compactSamplesD7Chunk074_component3_pos : compactSamplesD7Chunk074.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk074_component3_neg : compactSamplesD7Chunk074.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk074_component3 : compactSamplesD7Chunk074.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk074_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk074_component3_neg)

theorem compactSamplesD7Chunk074_checked : compactSamplesD7Chunk074.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk074_component0 compactSamplesD7Chunk074_component1 compactSamplesD7Chunk074_component2 compactSamplesD7Chunk074_component3

end Goldbach.DS6.Finite
