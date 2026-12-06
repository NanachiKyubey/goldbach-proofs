import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk005 : List (CompactSampleData 7) := [
  ⟨⟨![14336, 14512, 14600, 15040, 15216, 15304, 15392], 29⟩, ⟨⟨34200000000, 34440000000⟩, ⟨35506666648, 36057777658⟩, ⟨34720000000, 34600000000⟩, ⟨34720000000, 33706666866⟩⟩⟩]

theorem compactSamplesD7Chunk005_component0_pos : compactSamplesD7Chunk005.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk005_component0_neg : compactSamplesD7Chunk005.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk005_component0 : compactSamplesD7Chunk005.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk005_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk005_component0_neg)

theorem compactSamplesD7Chunk005_component1_pos : compactSamplesD7Chunk005.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk005_component1_neg : compactSamplesD7Chunk005.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk005_component1 : compactSamplesD7Chunk005.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk005_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk005_component1_neg)

theorem compactSamplesD7Chunk005_component2_pos : compactSamplesD7Chunk005.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk005_component2_neg : compactSamplesD7Chunk005.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk005_component2 : compactSamplesD7Chunk005.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk005_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk005_component2_neg)

theorem compactSamplesD7Chunk005_component3_pos : compactSamplesD7Chunk005.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk005_component3_neg : compactSamplesD7Chunk005.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk005_component3 : compactSamplesD7Chunk005.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk005_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk005_component3_neg)

theorem compactSamplesD7Chunk005_checked : compactSamplesD7Chunk005.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk005_component0 compactSamplesD7Chunk005_component1 compactSamplesD7Chunk005_component2 compactSamplesD7Chunk005_component3

def compactSamplesD7Chunk006 : List (CompactSampleData 7) := [
  ⟨⟨![12304, 12480, 12744, 12832, 13008, 13294, 13338], 25⟩, ⟨⟨34160000000, 34440000000⟩, ⟨35466666648, 36057777658⟩, ⟨34720000000, 34630000000⟩, ⟨34720000000, 33711111310⟩⟩⟩]

theorem compactSamplesD7Chunk006_component0_pos : compactSamplesD7Chunk006.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk006_component0_neg : compactSamplesD7Chunk006.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk006_component0 : compactSamplesD7Chunk006.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk006_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk006_component0_neg)

theorem compactSamplesD7Chunk006_component1_pos : compactSamplesD7Chunk006.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk006_component1_neg : compactSamplesD7Chunk006.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk006_component1 : compactSamplesD7Chunk006.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk006_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk006_component1_neg)

theorem compactSamplesD7Chunk006_component2_pos : compactSamplesD7Chunk006.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk006_component2_neg : compactSamplesD7Chunk006.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk006_component2 : compactSamplesD7Chunk006.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk006_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk006_component2_neg)

theorem compactSamplesD7Chunk006_component3_pos : compactSamplesD7Chunk006.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk006_component3_neg : compactSamplesD7Chunk006.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk006_component3 : compactSamplesD7Chunk006.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk006_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk006_component3_neg)

theorem compactSamplesD7Chunk006_checked : compactSamplesD7Chunk006.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk006_component0 compactSamplesD7Chunk006_component1 compactSamplesD7Chunk006_component2 compactSamplesD7Chunk006_component3

end Goldbach.DS6.Finite
