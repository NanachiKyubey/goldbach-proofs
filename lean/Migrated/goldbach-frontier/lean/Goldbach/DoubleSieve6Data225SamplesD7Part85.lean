import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk169 : List (CompactSampleData 7) := [
  ⟨⟨![7256, 7293, 7330, 7552, 7626, 8416, 8527], 15⟩, ⟨⟨29470000000, 29640000000⟩, ⟨30604444432, 30955555450⟩, ⟨29760000000, 29660000000⟩, ⟨29760000000, 28893531910⟩⟩⟩]

theorem compactSamplesD7Chunk169_component0_pos : compactSamplesD7Chunk169.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk169_component0_neg : compactSamplesD7Chunk169.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk169_component0 : compactSamplesD7Chunk169.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk169_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk169_component0_neg)

theorem compactSamplesD7Chunk169_component1_pos : compactSamplesD7Chunk169.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk169_component1_neg : compactSamplesD7Chunk169.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk169_component1 : compactSamplesD7Chunk169.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk169_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk169_component1_neg)

theorem compactSamplesD7Chunk169_component2_pos : compactSamplesD7Chunk169.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk169_component2_neg : compactSamplesD7Chunk169.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk169_component2 : compactSamplesD7Chunk169.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk169_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk169_component2_neg)

theorem compactSamplesD7Chunk169_component3_pos : compactSamplesD7Chunk169.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk169_component3_neg : compactSamplesD7Chunk169.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk169_component3 : compactSamplesD7Chunk169.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk169_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk169_component3_neg)

theorem compactSamplesD7Chunk169_checked : compactSamplesD7Chunk169.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk169_component0 compactSamplesD7Chunk169_component1 compactSamplesD7Chunk169_component2 compactSamplesD7Chunk169_component3

def compactSamplesD7Chunk170 : List (CompactSampleData 7) := [
  ⟨⟨![15614, 15660, 15826, 15955, 16155, 17675, 18315], 32⟩, ⟨⟨29470000000, 29640000000⟩, ⟨30613333320, 30955555450⟩, ⟨29760000000, 29670000000⟩, ⟨29760000000, 28893016038⟩⟩⟩]

theorem compactSamplesD7Chunk170_component0_pos : compactSamplesD7Chunk170.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk170_component0_neg : compactSamplesD7Chunk170.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk170_component0 : compactSamplesD7Chunk170.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk170_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk170_component0_neg)

theorem compactSamplesD7Chunk170_component1_pos : compactSamplesD7Chunk170.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk170_component1_neg : compactSamplesD7Chunk170.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk170_component1 : compactSamplesD7Chunk170.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk170_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk170_component1_neg)

theorem compactSamplesD7Chunk170_component2_pos : compactSamplesD7Chunk170.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk170_component2_neg : compactSamplesD7Chunk170.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk170_component2 : compactSamplesD7Chunk170.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk170_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk170_component2_neg)

theorem compactSamplesD7Chunk170_component3_pos : compactSamplesD7Chunk170.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk170_component3_neg : compactSamplesD7Chunk170.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk170_component3 : compactSamplesD7Chunk170.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk170_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk170_component3_neg)

theorem compactSamplesD7Chunk170_checked : compactSamplesD7Chunk170.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk170_component0 compactSamplesD7Chunk170_component1 compactSamplesD7Chunk170_component2 compactSamplesD7Chunk170_component3

end Goldbach.DS6.Finite
