import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk167 : List (CompactSampleData 7) := [
  ⟨⟨![15768, 15814, 15860, 15900, 15980, 17674, 18204], 32⟩, ⟨⟨29390000000, 29640000000⟩, ⟨30533333320, 30955555450⟩, ⟨29760000000, 29710000000⟩, ⟨29760000000, 28902936670⟩⟩⟩]

theorem compactSamplesD7Chunk167_component0_pos : compactSamplesD7Chunk167.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk167_component0_neg : compactSamplesD7Chunk167.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk167_component0 : compactSamplesD7Chunk167.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk167_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk167_component0_neg)

theorem compactSamplesD7Chunk167_component1_pos : compactSamplesD7Chunk167.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk167_component1_neg : compactSamplesD7Chunk167.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk167_component1 : compactSamplesD7Chunk167.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk167_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk167_component1_neg)

theorem compactSamplesD7Chunk167_component2_pos : compactSamplesD7Chunk167.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk167_component2_neg : compactSamplesD7Chunk167.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk167_component2 : compactSamplesD7Chunk167.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk167_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk167_component2_neg)

theorem compactSamplesD7Chunk167_component3_pos : compactSamplesD7Chunk167.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk167_component3_neg : compactSamplesD7Chunk167.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk167_component3 : compactSamplesD7Chunk167.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk167_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk167_component3_neg)

theorem compactSamplesD7Chunk167_checked : compactSamplesD7Chunk167.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk167_component0 compactSamplesD7Chunk167_component1 compactSamplesD7Chunk167_component2 compactSamplesD7Chunk167_component3

def compactSamplesD7Chunk168 : List (CompactSampleData 7) := [
  ⟨⟨![13727, 13773, 13819, 13988, 14068, 15448, 15977], 28⟩, ⟨⟨29430000000, 29640000000⟩, ⟨30573333320, 30955555450⟩, ⟨29760000000, 29690000000⟩, ⟨29760000000, 28897976354⟩⟩⟩]

theorem compactSamplesD7Chunk168_component0_pos : compactSamplesD7Chunk168.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk168_component0_neg : compactSamplesD7Chunk168.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk168_component0 : compactSamplesD7Chunk168.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk168_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk168_component0_neg)

theorem compactSamplesD7Chunk168_component1_pos : compactSamplesD7Chunk168.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk168_component1_neg : compactSamplesD7Chunk168.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk168_component1 : compactSamplesD7Chunk168.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk168_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk168_component1_neg)

theorem compactSamplesD7Chunk168_component2_pos : compactSamplesD7Chunk168.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk168_component2_neg : compactSamplesD7Chunk168.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk168_component2 : compactSamplesD7Chunk168.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk168_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk168_component2_neg)

theorem compactSamplesD7Chunk168_component3_pos : compactSamplesD7Chunk168.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk168_component3_neg : compactSamplesD7Chunk168.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk168_component3 : compactSamplesD7Chunk168.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk168_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk168_component3_neg)

theorem compactSamplesD7Chunk168_checked : compactSamplesD7Chunk168.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk168_component0 compactSamplesD7Chunk168_component1 compactSamplesD7Chunk168_component2 compactSamplesD7Chunk168_component3

end Goldbach.DS6.Finite
