import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk015 : List (CompactSampleData 7) := [
  ⟨⟨![16109, 16331, 17585, 17719, 17786, 18142, 18728], 34⟩, ⟨⟨34400000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34450000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk015_component0_pos : compactSamplesD7Chunk015.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk015_component0_neg : compactSamplesD7Chunk015.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk015_component0 : compactSamplesD7Chunk015.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk015_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk015_component0_neg)

theorem compactSamplesD7Chunk015_component1_pos : compactSamplesD7Chunk015.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk015_component1_neg : compactSamplesD7Chunk015.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk015_component1 : compactSamplesD7Chunk015.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk015_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk015_component1_neg)

theorem compactSamplesD7Chunk015_component2_pos : compactSamplesD7Chunk015.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk015_component2_neg : compactSamplesD7Chunk015.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk015_component2 : compactSamplesD7Chunk015.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk015_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk015_component2_neg)

theorem compactSamplesD7Chunk015_component3_pos : compactSamplesD7Chunk015.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk015_component3_neg : compactSamplesD7Chunk015.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk015_component3 : compactSamplesD7Chunk015.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk015_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk015_component3_neg)

theorem compactSamplesD7Chunk015_checked : compactSamplesD7Chunk015.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk015_component0 compactSamplesD7Chunk015_component1 compactSamplesD7Chunk015_component2 compactSamplesD7Chunk015_component3

def compactSamplesD7Chunk016 : List (CompactSampleData 7) := [
  ⟨⟨![13567, 13789, 15112, 15246, 15313, 15447, 15926], 29⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk016_component0_pos : compactSamplesD7Chunk016.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk016_component0_neg : compactSamplesD7Chunk016.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk016_component0 : compactSamplesD7Chunk016.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk016_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk016_component0_neg)

theorem compactSamplesD7Chunk016_component1_pos : compactSamplesD7Chunk016.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk016_component1_neg : compactSamplesD7Chunk016.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk016_component1 : compactSamplesD7Chunk016.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk016_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk016_component1_neg)

theorem compactSamplesD7Chunk016_component2_pos : compactSamplesD7Chunk016.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk016_component2_neg : compactSamplesD7Chunk016.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk016_component2 : compactSamplesD7Chunk016.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk016_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk016_component2_neg)

theorem compactSamplesD7Chunk016_component3_pos : compactSamplesD7Chunk016.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk016_component3_neg : compactSamplesD7Chunk016.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk016_component3 : compactSamplesD7Chunk016.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk016_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk016_component3_neg)

theorem compactSamplesD7Chunk016_checked : compactSamplesD7Chunk016.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk016_component0 compactSamplesD7Chunk016_component1 compactSamplesD7Chunk016_component2 compactSamplesD7Chunk016_component3

end Goldbach.DS6.Finite
