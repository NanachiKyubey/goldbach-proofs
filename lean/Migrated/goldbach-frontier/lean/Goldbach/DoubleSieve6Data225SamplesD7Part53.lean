import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk105 : List (CompactSampleData 7) := [
  ⟨⟨![9770, 9780, 9785, 9795, 10775, 10785, 11310], 20⟩, ⟨⟨34300000000, 34440000000⟩, ⟨35706666648, 36057777658⟩, ⟨34720000000, 34550000000⟩, ⟨34720000000, 33684444646⟩⟩⟩]

theorem compactSamplesD7Chunk105_component0_pos : compactSamplesD7Chunk105.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk105_component0_neg : compactSamplesD7Chunk105.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk105_component0 : compactSamplesD7Chunk105.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk105_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk105_component0_neg)

theorem compactSamplesD7Chunk105_component1_pos : compactSamplesD7Chunk105.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk105_component1_neg : compactSamplesD7Chunk105.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk105_component1 : compactSamplesD7Chunk105.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk105_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk105_component1_neg)

theorem compactSamplesD7Chunk105_component2_pos : compactSamplesD7Chunk105.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk105_component2_neg : compactSamplesD7Chunk105.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk105_component2 : compactSamplesD7Chunk105.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk105_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk105_component2_neg)

theorem compactSamplesD7Chunk105_component3_pos : compactSamplesD7Chunk105.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk105_component3_neg : compactSamplesD7Chunk105.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk105_component3 : compactSamplesD7Chunk105.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk105_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk105_component3_neg)

theorem compactSamplesD7Chunk105_checked : compactSamplesD7Chunk105.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk105_component0 compactSamplesD7Chunk105_component1 compactSamplesD7Chunk105_component2 compactSamplesD7Chunk105_component3

def compactSamplesD7Chunk106 : List (CompactSampleData 7) := [
  ⟨⟨![11603, 11641, 11660, 11988, 12955, 12993, 13560], 24⟩, ⟨⟨34340000000, 34440000000⟩, ⟨35746666648, 36057777658⟩, ⟨34720000000, 34520000000⟩, ⟨34720000000, 33680000202⟩⟩⟩]

theorem compactSamplesD7Chunk106_component0_pos : compactSamplesD7Chunk106.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk106_component0_neg : compactSamplesD7Chunk106.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk106_component0 : compactSamplesD7Chunk106.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk106_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk106_component0_neg)

theorem compactSamplesD7Chunk106_component1_pos : compactSamplesD7Chunk106.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk106_component1_neg : compactSamplesD7Chunk106.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk106_component1 : compactSamplesD7Chunk106.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk106_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk106_component1_neg)

theorem compactSamplesD7Chunk106_component2_pos : compactSamplesD7Chunk106.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk106_component2_neg : compactSamplesD7Chunk106.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk106_component2 : compactSamplesD7Chunk106.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk106_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk106_component2_neg)

theorem compactSamplesD7Chunk106_component3_pos : compactSamplesD7Chunk106.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk106_component3_neg : compactSamplesD7Chunk106.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk106_component3 : compactSamplesD7Chunk106.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk106_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk106_component3_neg)

theorem compactSamplesD7Chunk106_checked : compactSamplesD7Chunk106.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk106_component0 compactSamplesD7Chunk106_component1 compactSamplesD7Chunk106_component2 compactSamplesD7Chunk106_component3

end Goldbach.DS6.Finite
