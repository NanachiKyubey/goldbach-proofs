import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk181 : List (CompactSampleData 7) := [
  ⟨⟨![17022, 17426, 17904, 18194, 18695, 19697, 20662], 36⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

theorem compactSamplesD7Chunk181_component0_pos : compactSamplesD7Chunk181.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk181_component0_neg : compactSamplesD7Chunk181.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk181_component0 : compactSamplesD7Chunk181.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk181_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk181_component0_neg)

theorem compactSamplesD7Chunk181_component1_pos : compactSamplesD7Chunk181.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk181_component1_neg : compactSamplesD7Chunk181.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk181_component1 : compactSamplesD7Chunk181.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk181_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk181_component1_neg)

theorem compactSamplesD7Chunk181_component2_pos : compactSamplesD7Chunk181.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk181_component2_neg : compactSamplesD7Chunk181.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk181_component2 : compactSamplesD7Chunk181.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk181_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk181_component2_neg)

theorem compactSamplesD7Chunk181_component3_pos : compactSamplesD7Chunk181.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk181_component3_neg : compactSamplesD7Chunk181.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk181_component3 : compactSamplesD7Chunk181.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk181_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk181_component3_neg)

theorem compactSamplesD7Chunk181_checked : compactSamplesD7Chunk181.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk181_component0 compactSamplesD7Chunk181_component1 compactSamplesD7Chunk181_component2 compactSamplesD7Chunk181_component3

def compactSamplesD7Chunk182 : List (CompactSampleData 7) := [
  ⟨⟨![15014, 15436, 16006, 16144, 16732, 17507, 18361], 32⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30755555544, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28874206518⟩⟩⟩]

theorem compactSamplesD7Chunk182_component0_pos : compactSamplesD7Chunk182.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk182_component0_neg : compactSamplesD7Chunk182.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk182_component0 : compactSamplesD7Chunk182.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk182_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk182_component0_neg)

theorem compactSamplesD7Chunk182_component1_pos : compactSamplesD7Chunk182.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk182_component1_neg : compactSamplesD7Chunk182.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk182_component1 : compactSamplesD7Chunk182.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk182_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk182_component1_neg)

theorem compactSamplesD7Chunk182_component2_pos : compactSamplesD7Chunk182.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk182_component2_neg : compactSamplesD7Chunk182.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk182_component2 : compactSamplesD7Chunk182.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk182_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk182_component2_neg)

theorem compactSamplesD7Chunk182_component3_pos : compactSamplesD7Chunk182.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk182_component3_neg : compactSamplesD7Chunk182.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk182_component3 : compactSamplesD7Chunk182.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk182_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk182_component3_neg)

theorem compactSamplesD7Chunk182_checked : compactSamplesD7Chunk182.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk182_component0 compactSamplesD7Chunk182_component1 compactSamplesD7Chunk182_component2 compactSamplesD7Chunk182_component3

end Goldbach.DS6.Finite
