import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk195 : List (CompactSampleData 7) := [
  ⟨⟨![18942, 19374, 19620, 20362, 20770, 21804, 23128], 40⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30804444432, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28868730330⟩⟩⟩]

theorem compactSamplesD7Chunk195_component0_pos : compactSamplesD7Chunk195.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk195_component0_neg : compactSamplesD7Chunk195.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk195_component0 : compactSamplesD7Chunk195.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk195_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk195_component0_neg)

theorem compactSamplesD7Chunk195_component1_pos : compactSamplesD7Chunk195.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk195_component1_neg : compactSamplesD7Chunk195.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk195_component1 : compactSamplesD7Chunk195.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk195_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk195_component1_neg)

theorem compactSamplesD7Chunk195_component2_pos : compactSamplesD7Chunk195.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk195_component2_neg : compactSamplesD7Chunk195.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk195_component2 : compactSamplesD7Chunk195.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk195_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk195_component2_neg)

theorem compactSamplesD7Chunk195_component3_pos : compactSamplesD7Chunk195.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk195_component3_neg : compactSamplesD7Chunk195.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk195_component3 : compactSamplesD7Chunk195.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk195_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk195_component3_neg)

theorem compactSamplesD7Chunk195_checked : compactSamplesD7Chunk195.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk195_component0 compactSamplesD7Chunk195_component1 compactSamplesD7Chunk195_component2 compactSamplesD7Chunk195_component3

def compactSamplesD7Chunk196 : List (CompactSampleData 7) := [
  ⟨⟨![16151, 16644, 16857, 16982, 17357, 18480, 19929], 34⟩, ⟨⟨29670000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29570000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

theorem compactSamplesD7Chunk196_component0_pos : compactSamplesD7Chunk196.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk196_component0_neg : compactSamplesD7Chunk196.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk196_component0 : compactSamplesD7Chunk196.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk196_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk196_component0_neg)

theorem compactSamplesD7Chunk196_component1_pos : compactSamplesD7Chunk196.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk196_component1_neg : compactSamplesD7Chunk196.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk196_component1 : compactSamplesD7Chunk196.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk196_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk196_component1_neg)

theorem compactSamplesD7Chunk196_component2_pos : compactSamplesD7Chunk196.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk196_component2_neg : compactSamplesD7Chunk196.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk196_component2 : compactSamplesD7Chunk196.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk196_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk196_component2_neg)

theorem compactSamplesD7Chunk196_component3_pos : compactSamplesD7Chunk196.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk196_component3_neg : compactSamplesD7Chunk196.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk196_component3 : compactSamplesD7Chunk196.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk196_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk196_component3_neg)

theorem compactSamplesD7Chunk196_checked : compactSamplesD7Chunk196.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk196_component0 compactSamplesD7Chunk196_component1 compactSamplesD7Chunk196_component2 compactSamplesD7Chunk196_component3

end Goldbach.DS6.Finite
