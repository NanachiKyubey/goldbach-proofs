import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk045 : List (CompactSampleData 7) := [
  ⟨⟨![17238, 17305, 18326, 18460, 18794, 19395, 20082], 36⟩, ⟨⟨34440000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34420000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk045_component0_pos : compactSamplesD7Chunk045.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk045_component0_neg : compactSamplesD7Chunk045.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk045_component0 : compactSamplesD7Chunk045.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk045_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk045_component0_neg)

theorem compactSamplesD7Chunk045_component1_pos : compactSamplesD7Chunk045.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk045_component1_neg : compactSamplesD7Chunk045.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk045_component1 : compactSamplesD7Chunk045.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk045_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk045_component1_neg)

theorem compactSamplesD7Chunk045_component2_pos : compactSamplesD7Chunk045.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk045_component2_neg : compactSamplesD7Chunk045.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk045_component2 : compactSamplesD7Chunk045.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk045_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk045_component2_neg)

theorem compactSamplesD7Chunk045_component3_pos : compactSamplesD7Chunk045.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk045_component3_neg : compactSamplesD7Chunk045.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk045_component3 : compactSamplesD7Chunk045.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk045_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk045_component3_neg)

theorem compactSamplesD7Chunk045_checked : compactSamplesD7Chunk045.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk045_component0 compactSamplesD7Chunk045_component1 compactSamplesD7Chunk045_component2 compactSamplesD7Chunk045_component3

def compactSamplesD7Chunk046 : List (CompactSampleData 7) := [
  ⟨⟨![12795, 12862, 13874, 14008, 14075, 14588, 14998], 27⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk046_component0_pos : compactSamplesD7Chunk046.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk046_component0_neg : compactSamplesD7Chunk046.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk046_component0 : compactSamplesD7Chunk046.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk046_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk046_component0_neg)

theorem compactSamplesD7Chunk046_component1_pos : compactSamplesD7Chunk046.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk046_component1_neg : compactSamplesD7Chunk046.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk046_component1 : compactSamplesD7Chunk046.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk046_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk046_component1_neg)

theorem compactSamplesD7Chunk046_component2_pos : compactSamplesD7Chunk046.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk046_component2_neg : compactSamplesD7Chunk046.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk046_component2 : compactSamplesD7Chunk046.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk046_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk046_component2_neg)

theorem compactSamplesD7Chunk046_component3_pos : compactSamplesD7Chunk046.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk046_component3_neg : compactSamplesD7Chunk046.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk046_component3 : compactSamplesD7Chunk046.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk046_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk046_component3_neg)

theorem compactSamplesD7Chunk046_checked : compactSamplesD7Chunk046.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk046_component0 compactSamplesD7Chunk046_component1 compactSamplesD7Chunk046_component2 compactSamplesD7Chunk046_component3

end Goldbach.DS6.Finite
