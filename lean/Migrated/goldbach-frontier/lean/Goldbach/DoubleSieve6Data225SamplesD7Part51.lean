import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk101 : List (CompactSampleData 7) := [
  ⟨⟨![11097, 11154, 11187, 11935, 11997, 12436, 12994], 23⟩, ⟨⟨34470000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34410000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk101_component0_pos : compactSamplesD7Chunk101.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk101_component0_neg : compactSamplesD7Chunk101.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk101_component0 : compactSamplesD7Chunk101.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk101_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk101_component0_neg)

theorem compactSamplesD7Chunk101_component1_pos : compactSamplesD7Chunk101.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk101_component1_neg : compactSamplesD7Chunk101.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk101_component1 : compactSamplesD7Chunk101.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk101_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk101_component1_neg)

theorem compactSamplesD7Chunk101_component2_pos : compactSamplesD7Chunk101.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk101_component2_neg : compactSamplesD7Chunk101.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk101_component2 : compactSamplesD7Chunk101.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk101_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk101_component2_neg)

theorem compactSamplesD7Chunk101_component3_pos : compactSamplesD7Chunk101.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk101_component3_neg : compactSamplesD7Chunk101.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk101_component3 : compactSamplesD7Chunk101.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk101_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk101_component3_neg)

theorem compactSamplesD7Chunk101_checked : compactSamplesD7Chunk101.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk101_component0 compactSamplesD7Chunk101_component1 compactSamplesD7Chunk101_component2 compactSamplesD7Chunk101_component3

def compactSamplesD7Chunk102 : List (CompactSampleData 7) := [
  ⟨⟨![13927, 14089, 14170, 14332, 15576, 16028, 16278], 29⟩, ⟨⟨34510000000, 34440000000⟩, ⟨35866666648, 36057777658⟩, ⟨34720000000, 34380000000⟩, ⟨34720000000, 33666666870⟩⟩⟩]

theorem compactSamplesD7Chunk102_component0_pos : compactSamplesD7Chunk102.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk102_component0_neg : compactSamplesD7Chunk102.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk102_component0 : compactSamplesD7Chunk102.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk102_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk102_component0_neg)

theorem compactSamplesD7Chunk102_component1_pos : compactSamplesD7Chunk102.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk102_component1_neg : compactSamplesD7Chunk102.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk102_component1 : compactSamplesD7Chunk102.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk102_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk102_component1_neg)

theorem compactSamplesD7Chunk102_component2_pos : compactSamplesD7Chunk102.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk102_component2_neg : compactSamplesD7Chunk102.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk102_component2 : compactSamplesD7Chunk102.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk102_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk102_component2_neg)

theorem compactSamplesD7Chunk102_component3_pos : compactSamplesD7Chunk102.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk102_component3_neg : compactSamplesD7Chunk102.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk102_component3 : compactSamplesD7Chunk102.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk102_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk102_component3_neg)

theorem compactSamplesD7Chunk102_checked : compactSamplesD7Chunk102.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk102_component0 compactSamplesD7Chunk102_component1 compactSamplesD7Chunk102_component2 compactSamplesD7Chunk102_component3

end Goldbach.DS6.Finite
