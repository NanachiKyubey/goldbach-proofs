import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk025 : List (CompactSampleData 7) := [
  ⟨⟨![12795, 13084, 13874, 14008, 14120, 14409, 14910], 27⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk025_component0_pos : compactSamplesD7Chunk025.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk025_component0_neg : compactSamplesD7Chunk025.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk025_component0 : compactSamplesD7Chunk025.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk025_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk025_component0_neg)

theorem compactSamplesD7Chunk025_component1_pos : compactSamplesD7Chunk025.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk025_component1_neg : compactSamplesD7Chunk025.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk025_component1 : compactSamplesD7Chunk025.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk025_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk025_component1_neg)

theorem compactSamplesD7Chunk025_component2_pos : compactSamplesD7Chunk025.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk025_component2_neg : compactSamplesD7Chunk025.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk025_component2 : compactSamplesD7Chunk025.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk025_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk025_component2_neg)

theorem compactSamplesD7Chunk025_component3_pos : compactSamplesD7Chunk025.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk025_component3_neg : compactSamplesD7Chunk025.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk025_component3 : compactSamplesD7Chunk025.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk025_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk025_component3_neg)

theorem compactSamplesD7Chunk025_checked : compactSamplesD7Chunk025.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk025_component0 compactSamplesD7Chunk025_component1 compactSamplesD7Chunk025_component2 compactSamplesD7Chunk025_component3

def compactSamplesD7Chunk026 : List (CompactSampleData 7) := [
  ⟨⟨![14142, 14431, 15472, 15606, 15673, 16096, 16580], 30⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk026_component0_pos : compactSamplesD7Chunk026.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk026_component0_neg : compactSamplesD7Chunk026.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk026_component0 : compactSamplesD7Chunk026.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk026_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk026_component0_neg)

theorem compactSamplesD7Chunk026_component1_pos : compactSamplesD7Chunk026.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk026_component1_neg : compactSamplesD7Chunk026.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk026_component1 : compactSamplesD7Chunk026.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk026_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk026_component1_neg)

theorem compactSamplesD7Chunk026_component2_pos : compactSamplesD7Chunk026.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk026_component2_neg : compactSamplesD7Chunk026.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk026_component2 : compactSamplesD7Chunk026.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk026_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk026_component2_neg)

theorem compactSamplesD7Chunk026_component3_pos : compactSamplesD7Chunk026.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk026_component3_neg : compactSamplesD7Chunk026.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk026_component3 : compactSamplesD7Chunk026.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk026_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk026_component3_neg)

theorem compactSamplesD7Chunk026_checked : compactSamplesD7Chunk026.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk026_component0 compactSamplesD7Chunk026_component1 compactSamplesD7Chunk026_component2 compactSamplesD7Chunk026_component3

end Goldbach.DS6.Finite
