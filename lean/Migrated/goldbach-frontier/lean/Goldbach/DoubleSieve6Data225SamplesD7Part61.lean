import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk121 : List (CompactSampleData 7) := [
  ⟨⟨![8490, 8559, 9316, 9362, 9385, 9454, 10234], 18⟩, ⟨⟨29520000000, 29640000000⟩, ⟨30613333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28893016038⟩⟩⟩]

theorem compactSamplesD7Chunk121_component0_pos : compactSamplesD7Chunk121.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk121_component0_neg : compactSamplesD7Chunk121.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk121_component0 : compactSamplesD7Chunk121.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk121_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk121_component0_neg)

theorem compactSamplesD7Chunk121_component1_pos : compactSamplesD7Chunk121.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk121_component1_neg : compactSamplesD7Chunk121.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk121_component1 : compactSamplesD7Chunk121.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk121_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk121_component1_neg)

theorem compactSamplesD7Chunk121_component2_pos : compactSamplesD7Chunk121.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk121_component2_neg : compactSamplesD7Chunk121.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk121_component2 : compactSamplesD7Chunk121.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk121_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk121_component2_neg)

theorem compactSamplesD7Chunk121_component3_pos : compactSamplesD7Chunk121.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk121_component3_neg : compactSamplesD7Chunk121.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk121_component3 : compactSamplesD7Chunk121.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk121_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk121_component3_neg)

theorem compactSamplesD7Chunk121_checked : compactSamplesD7Chunk121.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk121_component0 compactSamplesD7Chunk121_component1 compactSamplesD7Chunk121_component2 compactSamplesD7Chunk121_component3

def compactSamplesD7Chunk122 : List (CompactSampleData 7) := [
  ⟨⟨![8467, 8536, 9293, 9385, 9408, 9477, 10234], 18⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30644444432, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28888571594⟩⟩⟩]

theorem compactSamplesD7Chunk122_component0_pos : compactSamplesD7Chunk122.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk122_component0_neg : compactSamplesD7Chunk122.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk122_component0 : compactSamplesD7Chunk122.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk122_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk122_component0_neg)

theorem compactSamplesD7Chunk122_component1_pos : compactSamplesD7Chunk122.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk122_component1_neg : compactSamplesD7Chunk122.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk122_component1 : compactSamplesD7Chunk122.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk122_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk122_component1_neg)

theorem compactSamplesD7Chunk122_component2_pos : compactSamplesD7Chunk122.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk122_component2_neg : compactSamplesD7Chunk122.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk122_component2 : compactSamplesD7Chunk122.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk122_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk122_component2_neg)

theorem compactSamplesD7Chunk122_component3_pos : compactSamplesD7Chunk122.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk122_component3_neg : compactSamplesD7Chunk122.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk122_component3 : compactSamplesD7Chunk122.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk122_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk122_component3_neg)

theorem compactSamplesD7Chunk122_checked : compactSamplesD7Chunk122.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk122_component0 compactSamplesD7Chunk122_component1 compactSamplesD7Chunk122_component2 compactSamplesD7Chunk122_component3

end Goldbach.DS6.Finite
