import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk155 : List (CompactSampleData 7) := [
  ⟨⟨![25066, 25383, 26028, 26309, 27195, 27633, 29586], 52⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

theorem compactSamplesD7Chunk155_component0_pos : compactSamplesD7Chunk155.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk155_component0_neg : compactSamplesD7Chunk155.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk155_component0 : compactSamplesD7Chunk155.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk155_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk155_component0_neg)

theorem compactSamplesD7Chunk155_component1_pos : compactSamplesD7Chunk155.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk155_component1_neg : compactSamplesD7Chunk155.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk155_component1 : compactSamplesD7Chunk155.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk155_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk155_component1_neg)

theorem compactSamplesD7Chunk155_component2_pos : compactSamplesD7Chunk155.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk155_component2_neg : compactSamplesD7Chunk155.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk155_component2 : compactSamplesD7Chunk155.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk155_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk155_component2_neg)

theorem compactSamplesD7Chunk155_component3_pos : compactSamplesD7Chunk155.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk155_component3_neg : compactSamplesD7Chunk155.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk155_component3 : compactSamplesD7Chunk155.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk155_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk155_component3_neg)

theorem compactSamplesD7Chunk155_checked : compactSamplesD7Chunk155.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk155_component0 compactSamplesD7Chunk155_component1 compactSamplesD7Chunk155_component2 compactSamplesD7Chunk155_component3

def compactSamplesD7Chunk156 : List (CompactSampleData 7) := [
  ⟨⟨![20028, 20345, 20995, 21386, 22203, 22381, 23862], 42⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

theorem compactSamplesD7Chunk156_component0_pos : compactSamplesD7Chunk156.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk156_component0_neg : compactSamplesD7Chunk156.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk156_component0 : compactSamplesD7Chunk156.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk156_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk156_component0_neg)

theorem compactSamplesD7Chunk156_component1_pos : compactSamplesD7Chunk156.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk156_component1_neg : compactSamplesD7Chunk156.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk156_component1 : compactSamplesD7Chunk156.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk156_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk156_component1_neg)

theorem compactSamplesD7Chunk156_component2_pos : compactSamplesD7Chunk156.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk156_component2_neg : compactSamplesD7Chunk156.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk156_component2 : compactSamplesD7Chunk156.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk156_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk156_component2_neg)

theorem compactSamplesD7Chunk156_component3_pos : compactSamplesD7Chunk156.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk156_component3_neg : compactSamplesD7Chunk156.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk156_component3 : compactSamplesD7Chunk156.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk156_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk156_component3_neg)

theorem compactSamplesD7Chunk156_checked : compactSamplesD7Chunk156.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk156_component0 compactSamplesD7Chunk156_component1 compactSamplesD7Chunk156_component2 compactSamplesD7Chunk156_component3

end Goldbach.DS6.Finite
