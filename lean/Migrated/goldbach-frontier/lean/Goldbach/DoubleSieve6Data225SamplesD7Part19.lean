import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk037 : List (CompactSampleData 7) := [
  ⟨⟨![21316, 21369, 21576, 21711, 21981, 23243, 23604], 43⟩, ⟨⟨34240000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34570000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

theorem compactSamplesD7Chunk037_component0_pos : compactSamplesD7Chunk037.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk037_component0_neg : compactSamplesD7Chunk037.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk037_component0 : compactSamplesD7Chunk037.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk037_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk037_component0_neg)

theorem compactSamplesD7Chunk037_component1_pos : compactSamplesD7Chunk037.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk037_component1_neg : compactSamplesD7Chunk037.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk037_component1 : compactSamplesD7Chunk037.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk037_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk037_component1_neg)

theorem compactSamplesD7Chunk037_component2_pos : compactSamplesD7Chunk037.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk037_component2_neg : compactSamplesD7Chunk037.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk037_component2 : compactSamplesD7Chunk037.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk037_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk037_component2_neg)

theorem compactSamplesD7Chunk037_component3_pos : compactSamplesD7Chunk037.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk037_component3_neg : compactSamplesD7Chunk037.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk037_component3 : compactSamplesD7Chunk037.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk037_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk037_component3_neg)

theorem compactSamplesD7Chunk037_checked : compactSamplesD7Chunk037.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk037_component0 compactSamplesD7Chunk037_component1 compactSamplesD7Chunk037_component2 compactSamplesD7Chunk037_component3

def compactSamplesD7Chunk038 : List (CompactSampleData 7) := [
  ⟨⟨![21212, 21265, 21472, 21889, 22159, 23145, 23658], 43⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

theorem compactSamplesD7Chunk038_component0_pos : compactSamplesD7Chunk038.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk038_component0_neg : compactSamplesD7Chunk038.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk038_component0 : compactSamplesD7Chunk038.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk038_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk038_component0_neg)

theorem compactSamplesD7Chunk038_component1_pos : compactSamplesD7Chunk038.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk038_component1_neg : compactSamplesD7Chunk038.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk038_component1 : compactSamplesD7Chunk038.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk038_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk038_component1_neg)

theorem compactSamplesD7Chunk038_component2_pos : compactSamplesD7Chunk038.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk038_component2_neg : compactSamplesD7Chunk038.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk038_component2 : compactSamplesD7Chunk038.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk038_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk038_component2_neg)

theorem compactSamplesD7Chunk038_component3_pos : compactSamplesD7Chunk038.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk038_component3_neg : compactSamplesD7Chunk038.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk038_component3 : compactSamplesD7Chunk038.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk038_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk038_component3_neg)

theorem compactSamplesD7Chunk038_checked : compactSamplesD7Chunk038.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk038_component0 compactSamplesD7Chunk038_component1 compactSamplesD7Chunk038_component2 compactSamplesD7Chunk038_component3

end Goldbach.DS6.Finite
