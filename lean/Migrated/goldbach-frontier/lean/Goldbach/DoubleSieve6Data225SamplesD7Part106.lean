import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk211 : List (CompactSampleData 7) := [
  ⟨⟨![14494, 14911, 15152, 15691, 16255, 16952, 18145], 31⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30804444432, 30955555450⟩, ⟨29760000000, 29610000000⟩, ⟨29760000000, 28868730330⟩⟩⟩]

theorem compactSamplesD7Chunk211_component0_pos : compactSamplesD7Chunk211.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk211_component0_neg : compactSamplesD7Chunk211.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk211_component0 : compactSamplesD7Chunk211.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk211_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk211_component0_neg)

theorem compactSamplesD7Chunk211_component1_pos : compactSamplesD7Chunk211.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk211_component1_neg : compactSamplesD7Chunk211.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk211_component1 : compactSamplesD7Chunk211.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk211_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk211_component1_neg)

theorem compactSamplesD7Chunk211_component2_pos : compactSamplesD7Chunk211.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk211_component2_neg : compactSamplesD7Chunk211.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk211_component2 : compactSamplesD7Chunk211.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk211_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk211_component2_neg)

theorem compactSamplesD7Chunk211_component3_pos : compactSamplesD7Chunk211.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk211_component3_neg : compactSamplesD7Chunk211.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk211_component3 : compactSamplesD7Chunk211.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk211_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk211_component3_neg)

theorem compactSamplesD7Chunk211_checked : compactSamplesD7Chunk211.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk211_component0 compactSamplesD7Chunk211_component1 compactSamplesD7Chunk211_component2 compactSamplesD7Chunk211_component3

def compactSamplesD7Chunk212 : List (CompactSampleData 7) := [
  ⟨⟨![13117, 13610, 13823, 13948, 14485, 15228, 16589], 28⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

theorem compactSamplesD7Chunk212_component0_pos : compactSamplesD7Chunk212.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk212_component0_neg : compactSamplesD7Chunk212.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk212_component0 : compactSamplesD7Chunk212.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk212_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk212_component0_neg)

theorem compactSamplesD7Chunk212_component1_pos : compactSamplesD7Chunk212.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk212_component1_neg : compactSamplesD7Chunk212.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk212_component1 : compactSamplesD7Chunk212.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk212_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk212_component1_neg)

theorem compactSamplesD7Chunk212_component2_pos : compactSamplesD7Chunk212.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk212_component2_neg : compactSamplesD7Chunk212.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk212_component2 : compactSamplesD7Chunk212.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk212_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk212_component2_neg)

theorem compactSamplesD7Chunk212_component3_pos : compactSamplesD7Chunk212.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk212_component3_neg : compactSamplesD7Chunk212.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk212_component3 : compactSamplesD7Chunk212.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk212_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk212_component3_neg)

theorem compactSamplesD7Chunk212_checked : compactSamplesD7Chunk212.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk212_component0 compactSamplesD7Chunk212_component1 compactSamplesD7Chunk212_component2 compactSamplesD7Chunk212_component3

end Goldbach.DS6.Finite
