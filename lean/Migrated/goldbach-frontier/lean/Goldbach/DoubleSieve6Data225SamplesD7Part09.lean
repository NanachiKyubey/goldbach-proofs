import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk017 : List (CompactSampleData 7) := [
  ⟨⟨![11288, 11508, 11684, 11772, 11948, 12278, 12322], 23⟩, ⟨⟨34200000000, 34440000000⟩, ⟨35506666648, 36057777658⟩, ⟨34720000000, 34600000000⟩, ⟨34720000000, 33706666866⟩⟩⟩]

theorem compactSamplesD7Chunk017_component0_pos : compactSamplesD7Chunk017.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk017_component0_neg : compactSamplesD7Chunk017.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk017_component0 : compactSamplesD7Chunk017.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk017_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk017_component0_neg)

theorem compactSamplesD7Chunk017_component1_pos : compactSamplesD7Chunk017.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk017_component1_neg : compactSamplesD7Chunk017.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk017_component1 : compactSamplesD7Chunk017.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk017_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk017_component1_neg)

theorem compactSamplesD7Chunk017_component2_pos : compactSamplesD7Chunk017.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk017_component2_neg : compactSamplesD7Chunk017.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk017_component2 : compactSamplesD7Chunk017.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk017_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk017_component2_neg)

theorem compactSamplesD7Chunk017_component3_pos : compactSamplesD7Chunk017.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk017_component3_neg : compactSamplesD7Chunk017.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk017_component3 : compactSamplesD7Chunk017.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk017_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk017_component3_neg)

theorem compactSamplesD7Chunk017_checked : compactSamplesD7Chunk017.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk017_component0 compactSamplesD7Chunk017_component1 compactSamplesD7Chunk017_component2 compactSamplesD7Chunk017_component3

def compactSamplesD7Chunk018 : List (CompactSampleData 7) := [
  ⟨⟨![12260, 12480, 12656, 12832, 13008, 13316, 13448], 25⟩, ⟨⟨34240000000, 34440000000⟩, ⟨35546666648, 36057777658⟩, ⟨34720000000, 34570000000⟩, ⟨34720000000, 33702222422⟩⟩⟩]

theorem compactSamplesD7Chunk018_component0_pos : compactSamplesD7Chunk018.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk018_component0_neg : compactSamplesD7Chunk018.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk018_component0 : compactSamplesD7Chunk018.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk018_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk018_component0_neg)

theorem compactSamplesD7Chunk018_component1_pos : compactSamplesD7Chunk018.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk018_component1_neg : compactSamplesD7Chunk018.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk018_component1 : compactSamplesD7Chunk018.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk018_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk018_component1_neg)

theorem compactSamplesD7Chunk018_component2_pos : compactSamplesD7Chunk018.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk018_component2_neg : compactSamplesD7Chunk018.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk018_component2 : compactSamplesD7Chunk018.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk018_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk018_component2_neg)

theorem compactSamplesD7Chunk018_component3_pos : compactSamplesD7Chunk018.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk018_component3_neg : compactSamplesD7Chunk018.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk018_component3 : compactSamplesD7Chunk018.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk018_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk018_component3_neg)

theorem compactSamplesD7Chunk018_checked : compactSamplesD7Chunk018.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk018_component0 compactSamplesD7Chunk018_component1 compactSamplesD7Chunk018_component2 compactSamplesD7Chunk018_component3

end Goldbach.DS6.Finite
