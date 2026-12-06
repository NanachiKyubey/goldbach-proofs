import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk137 : List (CompactSampleData 7) := [
  ⟨⟨![5964, 5973, 5991, 6009, 6024, 6429, 6810], 12⟩, ⟨⟨29520000000, 29640000000⟩, ⟨30613333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28893016038⟩⟩⟩]

theorem compactSamplesD7Chunk137_component0_pos : compactSamplesD7Chunk137.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk137_component0_neg : compactSamplesD7Chunk137.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk137_component0 : compactSamplesD7Chunk137.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk137_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk137_component0_neg)

theorem compactSamplesD7Chunk137_component1_pos : compactSamplesD7Chunk137.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk137_component1_neg : compactSamplesD7Chunk137.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk137_component1 : compactSamplesD7Chunk137.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk137_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk137_component1_neg)

theorem compactSamplesD7Chunk137_component2_pos : compactSamplesD7Chunk137.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk137_component2_neg : compactSamplesD7Chunk137.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk137_component2 : compactSamplesD7Chunk137.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk137_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk137_component2_neg)

theorem compactSamplesD7Chunk137_component3_pos : compactSamplesD7Chunk137.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk137_component3_neg : compactSamplesD7Chunk137.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk137_component3 : compactSamplesD7Chunk137.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk137_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk137_component3_neg)

theorem compactSamplesD7Chunk137_checked : compactSamplesD7Chunk137.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk137_component0 compactSamplesD7Chunk137_component1 compactSamplesD7Chunk137_component2 compactSamplesD7Chunk137_component3

def compactSamplesD7Chunk138 : List (CompactSampleData 7) := [
  ⟨⟨![15440, 15472, 16285, 16372, 16450, 17005, 18176], 32⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

theorem compactSamplesD7Chunk138_component0_pos : compactSamplesD7Chunk138.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk138_component0_neg : compactSamplesD7Chunk138.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk138_component0 : compactSamplesD7Chunk138.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk138_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk138_component0_neg)

theorem compactSamplesD7Chunk138_component1_pos : compactSamplesD7Chunk138.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk138_component1_neg : compactSamplesD7Chunk138.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk138_component1 : compactSamplesD7Chunk138.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk138_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk138_component1_neg)

theorem compactSamplesD7Chunk138_component2_pos : compactSamplesD7Chunk138.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk138_component2_neg : compactSamplesD7Chunk138.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk138_component2 : compactSamplesD7Chunk138.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk138_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk138_component2_neg)

theorem compactSamplesD7Chunk138_component3_pos : compactSamplesD7Chunk138.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk138_component3_neg : compactSamplesD7Chunk138.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk138_component3 : compactSamplesD7Chunk138.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk138_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk138_component3_neg)

theorem compactSamplesD7Chunk138_checked : compactSamplesD7Chunk138.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk138_component0 compactSamplesD7Chunk138_component1 compactSamplesD7Chunk138_component2 compactSamplesD7Chunk138_component3

end Goldbach.DS6.Finite
