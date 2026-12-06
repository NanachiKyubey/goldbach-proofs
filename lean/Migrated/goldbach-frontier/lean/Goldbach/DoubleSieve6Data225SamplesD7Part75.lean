import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk149 : List (CompactSampleData 7) := [
  ⟨⟨![17213, 17710, 18031, 18397, 18667, 19078, 20504], 36⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

theorem compactSamplesD7Chunk149_component0_pos : compactSamplesD7Chunk149.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk149_component0_neg : compactSamplesD7Chunk149.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk149_component0 : compactSamplesD7Chunk149.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk149_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk149_component0_neg)

theorem compactSamplesD7Chunk149_component1_pos : compactSamplesD7Chunk149.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk149_component1_neg : compactSamplesD7Chunk149.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk149_component1 : compactSamplesD7Chunk149.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk149_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk149_component1_neg)

theorem compactSamplesD7Chunk149_component2_pos : compactSamplesD7Chunk149.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk149_component2_neg : compactSamplesD7Chunk149.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk149_component2 : compactSamplesD7Chunk149.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk149_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk149_component2_neg)

theorem compactSamplesD7Chunk149_component3_pos : compactSamplesD7Chunk149.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk149_component3_neg : compactSamplesD7Chunk149.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk149_component3 : compactSamplesD7Chunk149.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk149_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk149_component3_neg)

theorem compactSamplesD7Chunk149_checked : compactSamplesD7Chunk149.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk149_component0 compactSamplesD7Chunk149_component1 compactSamplesD7Chunk149_component2 compactSamplesD7Chunk149_component3

def compactSamplesD7Chunk150 : List (CompactSampleData 7) := [
  ⟨⟨![13177, 13665, 13986, 14444, 14714, 14856, 15958], 28⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29530000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

theorem compactSamplesD7Chunk150_component0_pos : compactSamplesD7Chunk150.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk150_component0_neg : compactSamplesD7Chunk150.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk150_component0 : compactSamplesD7Chunk150.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk150_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk150_component0_neg)

theorem compactSamplesD7Chunk150_component1_pos : compactSamplesD7Chunk150.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk150_component1_neg : compactSamplesD7Chunk150.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk150_component1 : compactSamplesD7Chunk150.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk150_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk150_component1_neg)

theorem compactSamplesD7Chunk150_component2_pos : compactSamplesD7Chunk150.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk150_component2_neg : compactSamplesD7Chunk150.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk150_component2 : compactSamplesD7Chunk150.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk150_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk150_component2_neg)

theorem compactSamplesD7Chunk150_component3_pos : compactSamplesD7Chunk150.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk150_component3_neg : compactSamplesD7Chunk150.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk150_component3 : compactSamplesD7Chunk150.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk150_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk150_component3_neg)

theorem compactSamplesD7Chunk150_checked : compactSamplesD7Chunk150.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk150_component0 compactSamplesD7Chunk150_component1 compactSamplesD7Chunk150_component2 compactSamplesD7Chunk150_component3

end Goldbach.DS6.Finite
