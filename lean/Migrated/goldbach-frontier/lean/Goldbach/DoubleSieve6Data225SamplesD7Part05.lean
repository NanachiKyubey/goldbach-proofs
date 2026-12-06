import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk009 : List (CompactSampleData 7) := [
  ⟨⟨![11266, 11442, 11728, 11816, 12014, 12190, 12344], 23⟩, ⟨⟨34240000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34570000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

theorem compactSamplesD7Chunk009_component0_pos : compactSamplesD7Chunk009.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk009_component0_neg : compactSamplesD7Chunk009.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk009_component0 : compactSamplesD7Chunk009.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk009_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk009_component0_neg)

theorem compactSamplesD7Chunk009_component1_pos : compactSamplesD7Chunk009.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk009_component1_neg : compactSamplesD7Chunk009.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk009_component1 : compactSamplesD7Chunk009.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk009_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk009_component1_neg)

theorem compactSamplesD7Chunk009_component2_pos : compactSamplesD7Chunk009.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk009_component2_neg : compactSamplesD7Chunk009.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk009_component2 : compactSamplesD7Chunk009.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk009_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk009_component2_neg)

theorem compactSamplesD7Chunk009_component3_pos : compactSamplesD7Chunk009.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk009_component3_neg : compactSamplesD7Chunk009.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk009_component3 : compactSamplesD7Chunk009.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk009_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk009_component3_neg)

theorem compactSamplesD7Chunk009_checked : compactSamplesD7Chunk009.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk009_component0 compactSamplesD7Chunk009_component1 compactSamplesD7Chunk009_component2 compactSamplesD7Chunk009_component3

def compactSamplesD7Chunk010 : List (CompactSampleData 7) := [
  ⟨⟨![11222, 11398, 11684, 11860, 12058, 12234, 12344], 23⟩, ⟨⟨34280000000, 34440000000⟩, ⟨35586666648, 36057777658⟩, ⟨34720000000, 34540000000⟩, ⟨34720000000, 33697777978⟩⟩⟩]

theorem compactSamplesD7Chunk010_component0_pos : compactSamplesD7Chunk010.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk010_component0_neg : compactSamplesD7Chunk010.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk010_component0 : compactSamplesD7Chunk010.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk010_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk010_component0_neg)

theorem compactSamplesD7Chunk010_component1_pos : compactSamplesD7Chunk010.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk010_component1_neg : compactSamplesD7Chunk010.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk010_component1 : compactSamplesD7Chunk010.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk010_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk010_component1_neg)

theorem compactSamplesD7Chunk010_component2_pos : compactSamplesD7Chunk010.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk010_component2_neg : compactSamplesD7Chunk010.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk010_component2 : compactSamplesD7Chunk010.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk010_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk010_component2_neg)

theorem compactSamplesD7Chunk010_component3_pos : compactSamplesD7Chunk010.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk010_component3_neg : compactSamplesD7Chunk010.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk010_component3 : compactSamplesD7Chunk010.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk010_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk010_component3_neg)

theorem compactSamplesD7Chunk010_checked : compactSamplesD7Chunk010.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk010_component0 compactSamplesD7Chunk010_component1 compactSamplesD7Chunk010_component2 compactSamplesD7Chunk010_component3

end Goldbach.DS6.Finite
