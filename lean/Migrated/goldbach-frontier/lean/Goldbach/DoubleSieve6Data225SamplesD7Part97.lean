import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk193 : List (CompactSampleData 7) := [
  ⟨⟨![12273, 12725, 12771, 12863, 13779, 14344, 14845], 26⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30786666656, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28869762074⟩⟩⟩]

theorem compactSamplesD7Chunk193_component0_pos : compactSamplesD7Chunk193.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk193_component0_neg : compactSamplesD7Chunk193.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk193_component0 : compactSamplesD7Chunk193.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk193_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk193_component0_neg)

theorem compactSamplesD7Chunk193_component1_pos : compactSamplesD7Chunk193.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk193_component1_neg : compactSamplesD7Chunk193.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk193_component1 : compactSamplesD7Chunk193.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk193_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk193_component1_neg)

theorem compactSamplesD7Chunk193_component2_pos : compactSamplesD7Chunk193.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk193_component2_neg : compactSamplesD7Chunk193.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk193_component2 : compactSamplesD7Chunk193.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk193_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk193_component2_neg)

theorem compactSamplesD7Chunk193_component3_pos : compactSamplesD7Chunk193.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk193_component3_neg : compactSamplesD7Chunk193.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk193_component3 : compactSamplesD7Chunk193.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk193_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk193_component3_neg)

theorem compactSamplesD7Chunk193_checked : compactSamplesD7Chunk193.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk193_component0 compactSamplesD7Chunk193_component1 compactSamplesD7Chunk193_component2 compactSamplesD7Chunk193_component3

def compactSamplesD7Chunk194 : List (CompactSampleData 7) := [
  ⟨⟨![23507, 23897, 24115, 24631, 25122, 26694, 28434], 49⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

theorem compactSamplesD7Chunk194_component0_pos : compactSamplesD7Chunk194.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk194_component0_neg : compactSamplesD7Chunk194.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk194_component0 : compactSamplesD7Chunk194.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk194_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk194_component0_neg)

theorem compactSamplesD7Chunk194_component1_pos : compactSamplesD7Chunk194.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk194_component1_neg : compactSamplesD7Chunk194.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk194_component1 : compactSamplesD7Chunk194.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk194_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk194_component1_neg)

theorem compactSamplesD7Chunk194_component2_pos : compactSamplesD7Chunk194.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk194_component2_neg : compactSamplesD7Chunk194.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk194_component2 : compactSamplesD7Chunk194.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk194_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk194_component2_neg)

theorem compactSamplesD7Chunk194_component3_pos : compactSamplesD7Chunk194.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk194_component3_neg : compactSamplesD7Chunk194.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk194_component3 : compactSamplesD7Chunk194.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk194_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk194_component3_neg)

theorem compactSamplesD7Chunk194_checked : compactSamplesD7Chunk194.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk194_component0 compactSamplesD7Chunk194_component1 compactSamplesD7Chunk194_component2 compactSamplesD7Chunk194_component3

end Goldbach.DS6.Finite
