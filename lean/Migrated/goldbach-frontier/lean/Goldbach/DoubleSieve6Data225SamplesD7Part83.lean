import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk165 : List (CompactSampleData 7) := [
  ⟨⟨![13729, 13787, 14020, 14224, 14326, 14530, 16184], 28⟩, ⟨⟨29800000000, 29640000000⟩, ⟨30893333320, 30955555450⟩, ⟨29760000000, 29480000000⟩, ⟨29760000000, 28858293826⟩⟩⟩]

theorem compactSamplesD7Chunk165_component0_pos : compactSamplesD7Chunk165.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk165_component0_neg : compactSamplesD7Chunk165.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk165_component0 : compactSamplesD7Chunk165.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk165_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk165_component0_neg)

theorem compactSamplesD7Chunk165_component1_pos : compactSamplesD7Chunk165.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk165_component1_neg : compactSamplesD7Chunk165.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk165_component1 : compactSamplesD7Chunk165.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk165_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk165_component1_neg)

theorem compactSamplesD7Chunk165_component2_pos : compactSamplesD7Chunk165.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk165_component2_neg : compactSamplesD7Chunk165.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk165_component2 : compactSamplesD7Chunk165.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk165_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk165_component2_neg)

theorem compactSamplesD7Chunk165_component3_pos : compactSamplesD7Chunk165.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk165_component3_neg : compactSamplesD7Chunk165.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk165_component3 : compactSamplesD7Chunk165.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk165_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk165_component3_neg)

theorem compactSamplesD7Chunk165_checked : compactSamplesD7Chunk165.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk165_component0 compactSamplesD7Chunk165_component1 compactSamplesD7Chunk165_component2 compactSamplesD7Chunk165_component3

def compactSamplesD7Chunk166 : List (CompactSampleData 7) := [
  ⟨⟨![15863, 15921, 15950, 16154, 16256, 16460, 18596], 32⟩, ⟨⟨29840000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29460000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

theorem compactSamplesD7Chunk166_component0_pos : compactSamplesD7Chunk166.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk166_component0_neg : compactSamplesD7Chunk166.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk166_component0 : compactSamplesD7Chunk166.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk166_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk166_component0_neg)

theorem compactSamplesD7Chunk166_component1_pos : compactSamplesD7Chunk166.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk166_component1_neg : compactSamplesD7Chunk166.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk166_component1 : compactSamplesD7Chunk166.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk166_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk166_component1_neg)

theorem compactSamplesD7Chunk166_component2_pos : compactSamplesD7Chunk166.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk166_component2_neg : compactSamplesD7Chunk166.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk166_component2 : compactSamplesD7Chunk166.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk166_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk166_component2_neg)

theorem compactSamplesD7Chunk166_component3_pos : compactSamplesD7Chunk166.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk166_component3_neg : compactSamplesD7Chunk166.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk166_component3 : compactSamplesD7Chunk166.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk166_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk166_component3_neg)

theorem compactSamplesD7Chunk166_checked : compactSamplesD7Chunk166.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk166_component0 compactSamplesD7Chunk166_component1 compactSamplesD7Chunk166_component2 compactSamplesD7Chunk166_component3

end Goldbach.DS6.Finite
