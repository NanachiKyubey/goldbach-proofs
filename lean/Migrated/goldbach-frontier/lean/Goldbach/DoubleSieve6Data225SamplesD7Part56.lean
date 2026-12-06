import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk111 : List (CompactSampleData 7) := [
  ⟨⟨![3262, 3304, 3332, 3738, 3794, 3822, 3948], 7⟩, ⟨⟨34420000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34460000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk111_component0_pos : compactSamplesD7Chunk111.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk111_component0_neg : compactSamplesD7Chunk111.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk111_component0 : compactSamplesD7Chunk111.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk111_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk111_component0_neg)

theorem compactSamplesD7Chunk111_component1_pos : compactSamplesD7Chunk111.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk111_component1_neg : compactSamplesD7Chunk111.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk111_component1 : compactSamplesD7Chunk111.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk111_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk111_component1_neg)

theorem compactSamplesD7Chunk111_component2_pos : compactSamplesD7Chunk111.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk111_component2_neg : compactSamplesD7Chunk111.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk111_component2 : compactSamplesD7Chunk111.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk111_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk111_component2_neg)

theorem compactSamplesD7Chunk111_component3_pos : compactSamplesD7Chunk111.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk111_component3_neg : compactSamplesD7Chunk111.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk111_component3 : compactSamplesD7Chunk111.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk111_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk111_component3_neg)

theorem compactSamplesD7Chunk111_checked : compactSamplesD7Chunk111.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk111_component0 compactSamplesD7Chunk111_component1 compactSamplesD7Chunk111_component2 compactSamplesD7Chunk111_component3

def compactSamplesD7Chunk112 : List (CompactSampleData 7) := [
  ⟨⟨![15732, 15968, 16086, 16322, 17951, 18157, 18584], 33⟩, ⟨⟨34460000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34430000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

theorem compactSamplesD7Chunk112_component0_pos : compactSamplesD7Chunk112.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk112_component0_neg : compactSamplesD7Chunk112.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk112_component0 : compactSamplesD7Chunk112.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk112_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk112_component0_neg)

theorem compactSamplesD7Chunk112_component1_pos : compactSamplesD7Chunk112.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk112_component1_neg : compactSamplesD7Chunk112.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk112_component1 : compactSamplesD7Chunk112.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk112_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk112_component1_neg)

theorem compactSamplesD7Chunk112_component2_pos : compactSamplesD7Chunk112.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk112_component2_neg : compactSamplesD7Chunk112.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk112_component2 : compactSamplesD7Chunk112.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk112_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk112_component2_neg)

theorem compactSamplesD7Chunk112_component3_pos : compactSamplesD7Chunk112.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk112_component3_neg : compactSamplesD7Chunk112.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk112_component3 : compactSamplesD7Chunk112.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk112_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk112_component3_neg)

theorem compactSamplesD7Chunk112_checked : compactSamplesD7Chunk112.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk112_component0 compactSamplesD7Chunk112_component1 compactSamplesD7Chunk112_component2 compactSamplesD7Chunk112_component3

end Goldbach.DS6.Finite
