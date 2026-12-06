import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk185 : List (CompactSampleData 7) := [
  ⟨⟨![15974, 16540, 16814, 17354, 17670, 18472, 19576], 34⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30764444432, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28873690646⟩⟩⟩]

theorem compactSamplesD7Chunk185_component0_pos : compactSamplesD7Chunk185.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk185_component0_neg : compactSamplesD7Chunk185.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk185_component0 : compactSamplesD7Chunk185.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk185_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk185_component0_neg)

theorem compactSamplesD7Chunk185_component1_pos : compactSamplesD7Chunk185.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk185_component1_neg : compactSamplesD7Chunk185.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk185_component1 : compactSamplesD7Chunk185.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk185_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk185_component1_neg)

theorem compactSamplesD7Chunk185_component2_pos : compactSamplesD7Chunk185.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk185_component2_neg : compactSamplesD7Chunk185.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk185_component2 : compactSamplesD7Chunk185.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk185_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk185_component2_neg)

theorem compactSamplesD7Chunk185_component3_pos : compactSamplesD7Chunk185.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk185_component3_neg : compactSamplesD7Chunk185.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk185_component3 : compactSamplesD7Chunk185.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk185_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk185_component3_neg)

theorem compactSamplesD7Chunk185_checked : compactSamplesD7Chunk185.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk185_component0 compactSamplesD7Chunk185_component1 compactSamplesD7Chunk185_component2 compactSamplesD7Chunk185_component3

def compactSamplesD7Chunk186 : List (CompactSampleData 7) := [
  ⟨⟨![16518, 17198, 17439, 17578, 17856, 19036, 20375], 35⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

theorem compactSamplesD7Chunk186_component0_pos : compactSamplesD7Chunk186.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk186_component0_neg : compactSamplesD7Chunk186.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk186_component0 : compactSamplesD7Chunk186.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk186_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk186_component0_neg)

theorem compactSamplesD7Chunk186_component1_pos : compactSamplesD7Chunk186.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk186_component1_neg : compactSamplesD7Chunk186.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk186_component1 : compactSamplesD7Chunk186.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk186_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk186_component1_neg)

theorem compactSamplesD7Chunk186_component2_pos : compactSamplesD7Chunk186.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk186_component2_neg : compactSamplesD7Chunk186.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk186_component2 : compactSamplesD7Chunk186.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk186_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk186_component2_neg)

theorem compactSamplesD7Chunk186_component3_pos : compactSamplesD7Chunk186.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk186_component3_neg : compactSamplesD7Chunk186.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk186_component3 : compactSamplesD7Chunk186.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk186_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk186_component3_neg)

theorem compactSamplesD7Chunk186_checked : compactSamplesD7Chunk186.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk186_component0 compactSamplesD7Chunk186_component1 compactSamplesD7Chunk186_component2 compactSamplesD7Chunk186_component3

end Goldbach.DS6.Finite
