import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk077 : List (CompactSampleData 7) := [
  ⟨⟨![16460, 16541, 16813, 17225, 17600, 18649, 19112], 34⟩, ⟨⟨34310000000, 34440000000⟩, ⟨35666666648, 36057777658⟩, ⟨34720000000, 34530000000⟩, ⟨34720000000, 33688889090⟩⟩⟩]

theorem compactSamplesD7Chunk077_component0_pos : compactSamplesD7Chunk077.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk077_component0_neg : compactSamplesD7Chunk077.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk077_component0 : compactSamplesD7Chunk077.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk077_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk077_component0_neg)

theorem compactSamplesD7Chunk077_component1_pos : compactSamplesD7Chunk077.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk077_component1_neg : compactSamplesD7Chunk077.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk077_component1 : compactSamplesD7Chunk077.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk077_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk077_component1_neg)

theorem compactSamplesD7Chunk077_component2_pos : compactSamplesD7Chunk077.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk077_component2_neg : compactSamplesD7Chunk077.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk077_component2 : compactSamplesD7Chunk077.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk077_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk077_component2_neg)

theorem compactSamplesD7Chunk077_component3_pos : compactSamplesD7Chunk077.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk077_component3_neg : compactSamplesD7Chunk077.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk077_component3 : compactSamplesD7Chunk077.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk077_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk077_component3_neg)

theorem compactSamplesD7Chunk077_checked : compactSamplesD7Chunk077.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk077_component0 compactSamplesD7Chunk077_component1 compactSamplesD7Chunk077_component2 compactSamplesD7Chunk077_component3

def compactSamplesD7Chunk078 : List (CompactSampleData 7) := [
  ⟨⟨![12498, 12579, 12932, 13094, 13550, 14367, 14580], 26⟩, ⟨⟨34350000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34500000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk078_component0_pos : compactSamplesD7Chunk078.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk078_component0_neg : compactSamplesD7Chunk078.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk078_component0 : compactSamplesD7Chunk078.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk078_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk078_component0_neg)

theorem compactSamplesD7Chunk078_component1_pos : compactSamplesD7Chunk078.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk078_component1_neg : compactSamplesD7Chunk078.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk078_component1 : compactSamplesD7Chunk078.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk078_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk078_component1_neg)

theorem compactSamplesD7Chunk078_component2_pos : compactSamplesD7Chunk078.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk078_component2_neg : compactSamplesD7Chunk078.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk078_component2 : compactSamplesD7Chunk078.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk078_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk078_component2_neg)

theorem compactSamplesD7Chunk078_component3_pos : compactSamplesD7Chunk078.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk078_component3_neg : compactSamplesD7Chunk078.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk078_component3 : compactSamplesD7Chunk078.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk078_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk078_component3_neg)

theorem compactSamplesD7Chunk078_checked : compactSamplesD7Chunk078.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk078_component0 compactSamplesD7Chunk078_component1 compactSamplesD7Chunk078_component2 compactSamplesD7Chunk078_component3

end Goldbach.DS6.Finite
