import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk143 : List (CompactSampleData 7) := [
  ⟨⟨![8418, 8958, 8976, 9018, 9591, 9633, 10206], 18⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

theorem compactSamplesD7Chunk143_component0_pos : compactSamplesD7Chunk143.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk143_component0_neg : compactSamplesD7Chunk143.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk143_component0 : compactSamplesD7Chunk143.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk143_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk143_component0_neg)

theorem compactSamplesD7Chunk143_component1_pos : compactSamplesD7Chunk143.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk143_component1_neg : compactSamplesD7Chunk143.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk143_component1 : compactSamplesD7Chunk143.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk143_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk143_component1_neg)

theorem compactSamplesD7Chunk143_component2_pos : compactSamplesD7Chunk143.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk143_component2_neg : compactSamplesD7Chunk143.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk143_component2 : compactSamplesD7Chunk143.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk143_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk143_component2_neg)

theorem compactSamplesD7Chunk143_component3_pos : compactSamplesD7Chunk143.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk143_component3_neg : compactSamplesD7Chunk143.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk143_component3 : compactSamplesD7Chunk143.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk143_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk143_component3_neg)

theorem compactSamplesD7Chunk143_checked : compactSamplesD7Chunk143.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk143_component0 compactSamplesD7Chunk143_component1 compactSamplesD7Chunk143_component2 compactSamplesD7Chunk143_component3

def compactSamplesD7Chunk144 : List (CompactSampleData 7) := [
  ⟨⟨![7930, 8460, 8487, 8505, 9077, 9101, 9640], 17⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

theorem compactSamplesD7Chunk144_component0_pos : compactSamplesD7Chunk144.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk144_component0_neg : compactSamplesD7Chunk144.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk144_component0 : compactSamplesD7Chunk144.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk144_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk144_component0_neg)

theorem compactSamplesD7Chunk144_component1_pos : compactSamplesD7Chunk144.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk144_component1_neg : compactSamplesD7Chunk144.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk144_component1 : compactSamplesD7Chunk144.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk144_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk144_component1_neg)

theorem compactSamplesD7Chunk144_component2_pos : compactSamplesD7Chunk144.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk144_component2_neg : compactSamplesD7Chunk144.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk144_component2 : compactSamplesD7Chunk144.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk144_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk144_component2_neg)

theorem compactSamplesD7Chunk144_component3_pos : compactSamplesD7Chunk144.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk144_component3_neg : compactSamplesD7Chunk144.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk144_component3 : compactSamplesD7Chunk144.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk144_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk144_component3_neg)

theorem compactSamplesD7Chunk144_checked : compactSamplesD7Chunk144.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk144_component0 compactSamplesD7Chunk144_component1 compactSamplesD7Chunk144_component2 compactSamplesD7Chunk144_component3

end Goldbach.DS6.Finite
