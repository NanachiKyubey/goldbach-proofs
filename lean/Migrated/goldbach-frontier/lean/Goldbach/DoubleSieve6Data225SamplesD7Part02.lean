import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk003 : List (CompactSampleData 7) := [
  ⟨⟨![13408, 13584, 13672, 13936, 14112, 14222, 14266], 27⟩, ⟨⟨34120000000, 34440000000⟩, ⟨35426666648, 36057777658⟩, ⟨34720000000, 34660000000⟩, ⟨34720000000, 33715555754⟩⟩⟩]

theorem compactSamplesD7Chunk003_component0_pos : compactSamplesD7Chunk003.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk003_component0_neg : compactSamplesD7Chunk003.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk003_component0 : compactSamplesD7Chunk003.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk003_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk003_component0_neg)

theorem compactSamplesD7Chunk003_component1_pos : compactSamplesD7Chunk003.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk003_component1_neg : compactSamplesD7Chunk003.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk003_component1 : compactSamplesD7Chunk003.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk003_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk003_component1_neg)

theorem compactSamplesD7Chunk003_component2_pos : compactSamplesD7Chunk003.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk003_component2_neg : compactSamplesD7Chunk003.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk003_component2 : compactSamplesD7Chunk003.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk003_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk003_component2_neg)

theorem compactSamplesD7Chunk003_component3_pos : compactSamplesD7Chunk003.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk003_component3_neg : compactSamplesD7Chunk003.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk003_component3 : compactSamplesD7Chunk003.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk003_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk003_component3_neg)

theorem compactSamplesD7Chunk003_checked : compactSamplesD7Chunk003.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk003_component0 compactSamplesD7Chunk003_component1 compactSamplesD7Chunk003_component2 compactSamplesD7Chunk003_component3

def compactSamplesD7Chunk004 : List (CompactSampleData 7) := [
  ⟨⟨![14380, 14556, 14644, 14996, 15172, 15260, 15392], 29⟩, ⟨⟨34160000000, 34440000000⟩, ⟨35466666648, 36057777658⟩, ⟨34720000000, 34630000000⟩, ⟨34720000000, 33711111310⟩⟩⟩]

theorem compactSamplesD7Chunk004_component0_pos : compactSamplesD7Chunk004.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk004_component0_neg : compactSamplesD7Chunk004.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk004_component0 : compactSamplesD7Chunk004.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk004_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk004_component0_neg)

theorem compactSamplesD7Chunk004_component1_pos : compactSamplesD7Chunk004.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk004_component1_neg : compactSamplesD7Chunk004.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk004_component1 : compactSamplesD7Chunk004.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk004_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk004_component1_neg)

theorem compactSamplesD7Chunk004_component2_pos : compactSamplesD7Chunk004.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk004_component2_neg : compactSamplesD7Chunk004.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk004_component2 : compactSamplesD7Chunk004.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk004_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk004_component2_neg)

theorem compactSamplesD7Chunk004_component3_pos : compactSamplesD7Chunk004.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk004_component3_neg : compactSamplesD7Chunk004.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk004_component3 : compactSamplesD7Chunk004.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk004_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk004_component3_neg)

theorem compactSamplesD7Chunk004_checked : compactSamplesD7Chunk004.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk004_component0 compactSamplesD7Chunk004_component1 compactSamplesD7Chunk004_component2 compactSamplesD7Chunk004_component3

end Goldbach.DS6.Finite
