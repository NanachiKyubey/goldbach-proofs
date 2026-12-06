import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk217 : List (CompactSampleData 7) := [
  ⟨⟨![14818, 14936, 15208, 15458, 15745, 16794, 18641], 31⟩, ⟨⟨29700000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

theorem compactSamplesD7Chunk217_component0_pos : compactSamplesD7Chunk217.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk217_component0_neg : compactSamplesD7Chunk217.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk217_component0 : compactSamplesD7Chunk217.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk217_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk217_component0_neg)

theorem compactSamplesD7Chunk217_component1_pos : compactSamplesD7Chunk217.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk217_component1_neg : compactSamplesD7Chunk217.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk217_component1 : compactSamplesD7Chunk217.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk217_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk217_component1_neg)

theorem compactSamplesD7Chunk217_component2_pos : compactSamplesD7Chunk217.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk217_component2_neg : compactSamplesD7Chunk217.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk217_component2 : compactSamplesD7Chunk217.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk217_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk217_component2_neg)

theorem compactSamplesD7Chunk217_component3_pos : compactSamplesD7Chunk217.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk217_component3_neg : compactSamplesD7Chunk217.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk217_component3 : compactSamplesD7Chunk217.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk217_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk217_component3_neg)

theorem compactSamplesD7Chunk217_checked : compactSamplesD7Chunk217.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk217_component0 compactSamplesD7Chunk217_component1 compactSamplesD7Chunk217_component2 compactSamplesD7Chunk217_component3

def compactSamplesD7Chunk218 : List (CompactSampleData 7) := [
  ⟨⟨![16423, 16541, 16600, 16850, 17137, 18288, 20561], 34⟩, ⟨⟨29740000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

theorem compactSamplesD7Chunk218_component0_pos : compactSamplesD7Chunk218.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk218_component0_neg : compactSamplesD7Chunk218.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk218_component0 : compactSamplesD7Chunk218.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk218_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk218_component0_neg)

theorem compactSamplesD7Chunk218_component1_pos : compactSamplesD7Chunk218.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk218_component1_neg : compactSamplesD7Chunk218.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk218_component1 : compactSamplesD7Chunk218.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk218_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk218_component1_neg)

theorem compactSamplesD7Chunk218_component2_pos : compactSamplesD7Chunk218.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk218_component2_neg : compactSamplesD7Chunk218.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk218_component2 : compactSamplesD7Chunk218.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk218_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk218_component2_neg)

theorem compactSamplesD7Chunk218_component3_pos : compactSamplesD7Chunk218.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk218_component3_neg : compactSamplesD7Chunk218.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk218_component3 : compactSamplesD7Chunk218.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk218_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk218_component3_neg)

theorem compactSamplesD7Chunk218_checked : compactSamplesD7Chunk218.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk218_component0 compactSamplesD7Chunk218_component1 compactSamplesD7Chunk218_component2 compactSamplesD7Chunk218_component3

end Goldbach.DS6.Finite
