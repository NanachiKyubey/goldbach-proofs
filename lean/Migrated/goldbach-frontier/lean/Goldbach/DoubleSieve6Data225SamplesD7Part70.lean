import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk139 : List (CompactSampleData 7) := [
  ⟨⟨![9951, 9974, 10769, 10884, 10953, 11137, 11932], 21⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30684444432, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28883611278⟩⟩⟩]

theorem compactSamplesD7Chunk139_component0_pos : compactSamplesD7Chunk139.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk139_component0_neg : compactSamplesD7Chunk139.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk139_component0 : compactSamplesD7Chunk139.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk139_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk139_component0_neg)

theorem compactSamplesD7Chunk139_component1_pos : compactSamplesD7Chunk139.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk139_component1_neg : compactSamplesD7Chunk139.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk139_component1 : compactSamplesD7Chunk139.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk139_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk139_component1_neg)

theorem compactSamplesD7Chunk139_component2_pos : compactSamplesD7Chunk139.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk139_component2_neg : compactSamplesD7Chunk139.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk139_component2 : compactSamplesD7Chunk139.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk139_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk139_component2_neg)

theorem compactSamplesD7Chunk139_component3_pos : compactSamplesD7Chunk139.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk139_component3_neg : compactSamplesD7Chunk139.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk139_component3 : compactSamplesD7Chunk139.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk139_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk139_component3_neg)

theorem compactSamplesD7Chunk139_checked : compactSamplesD7Chunk139.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk139_component0 compactSamplesD7Chunk139_component1 compactSamplesD7Chunk139_component2 compactSamplesD7Chunk139_component3

def compactSamplesD7Chunk140 : List (CompactSampleData 7) := [
  ⟨⟨![8490, 8513, 9270, 9316, 9408, 9569, 10234], 18⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

theorem compactSamplesD7Chunk140_component0_pos : compactSamplesD7Chunk140.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk140_component0_neg : compactSamplesD7Chunk140.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk140_component0 : compactSamplesD7Chunk140.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk140_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk140_component0_neg)

theorem compactSamplesD7Chunk140_component1_pos : compactSamplesD7Chunk140.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk140_component1_neg : compactSamplesD7Chunk140.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk140_component1 : compactSamplesD7Chunk140.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk140_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk140_component1_neg)

theorem compactSamplesD7Chunk140_component2_pos : compactSamplesD7Chunk140.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk140_component2_neg : compactSamplesD7Chunk140.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk140_component2 : compactSamplesD7Chunk140.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk140_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk140_component2_neg)

theorem compactSamplesD7Chunk140_component3_pos : compactSamplesD7Chunk140.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk140_component3_neg : compactSamplesD7Chunk140.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk140_component3 : compactSamplesD7Chunk140.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk140_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk140_component3_neg)

theorem compactSamplesD7Chunk140_checked : compactSamplesD7Chunk140.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk140_component0 compactSamplesD7Chunk140_component1 compactSamplesD7Chunk140_component2 compactSamplesD7Chunk140_component3

end Goldbach.DS6.Finite
