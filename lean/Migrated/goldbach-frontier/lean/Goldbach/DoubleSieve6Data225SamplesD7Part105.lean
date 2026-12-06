import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk209 : List (CompactSampleData 7) := [
  ⟨⟨![15051, 15549, 15632, 15798, 17176, 17605, 18389], 32⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30786666656, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28869762074⟩⟩⟩]

theorem compactSamplesD7Chunk209_component0_pos : compactSamplesD7Chunk209.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk209_component0_neg : compactSamplesD7Chunk209.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk209_component0 : compactSamplesD7Chunk209.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk209_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk209_component0_neg)

theorem compactSamplesD7Chunk209_component1_pos : compactSamplesD7Chunk209.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk209_component1_neg : compactSamplesD7Chunk209.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk209_component1 : compactSamplesD7Chunk209.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk209_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk209_component1_neg)

theorem compactSamplesD7Chunk209_component2_pos : compactSamplesD7Chunk209.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk209_component2_neg : compactSamplesD7Chunk209.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk209_component2 : compactSamplesD7Chunk209.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk209_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk209_component2_neg)

theorem compactSamplesD7Chunk209_component3_pos : compactSamplesD7Chunk209.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk209_component3_neg : compactSamplesD7Chunk209.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk209_component3 : compactSamplesD7Chunk209.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk209_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk209_component3_neg)

theorem compactSamplesD7Chunk209_checked : compactSamplesD7Chunk209.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk209_component0 compactSamplesD7Chunk209_component1 compactSamplesD7Chunk209_component2 compactSamplesD7Chunk209_component3

def compactSamplesD7Chunk210 : List (CompactSampleData 7) := [
  ⟨⟨![14141, 14516, 14729, 14950, 15583, 16382, 17699], 30⟩, ⟨⟨29580000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

theorem compactSamplesD7Chunk210_component0_pos : compactSamplesD7Chunk210.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk210_component0_neg : compactSamplesD7Chunk210.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk210_component0 : compactSamplesD7Chunk210.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk210_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk210_component0_neg)

theorem compactSamplesD7Chunk210_component1_pos : compactSamplesD7Chunk210.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk210_component1_neg : compactSamplesD7Chunk210.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk210_component1 : compactSamplesD7Chunk210.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk210_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk210_component1_neg)

theorem compactSamplesD7Chunk210_component2_pos : compactSamplesD7Chunk210.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk210_component2_neg : compactSamplesD7Chunk210.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk210_component2 : compactSamplesD7Chunk210.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk210_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk210_component2_neg)

theorem compactSamplesD7Chunk210_component3_pos : compactSamplesD7Chunk210.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk210_component3_neg : compactSamplesD7Chunk210.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk210_component3 : compactSamplesD7Chunk210.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk210_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk210_component3_neg)

theorem compactSamplesD7Chunk210_checked : compactSamplesD7Chunk210.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk210_component0 compactSamplesD7Chunk210_component1 compactSamplesD7Chunk210_component2 compactSamplesD7Chunk210_component3

end Goldbach.DS6.Finite
