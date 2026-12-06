import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk221 : List (CompactSampleData 7) := [
  ⟨⟨![17409, 17548, 17789, 19251, 19427, 19938, 21838], 37⟩, ⟨⟨29610000000, 29640000000⟩, ⟨30844444432, 30955555450⟩, ⟨29760000000, 29640000000⟩, ⟨29760000000, 28863770014⟩⟩⟩]

theorem compactSamplesD7Chunk221_component0_pos : compactSamplesD7Chunk221.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk221_component0_neg : compactSamplesD7Chunk221.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk221_component0 : compactSamplesD7Chunk221.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk221_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk221_component0_neg)

theorem compactSamplesD7Chunk221_component1_pos : compactSamplesD7Chunk221.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk221_component1_neg : compactSamplesD7Chunk221.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk221_component1 : compactSamplesD7Chunk221.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk221_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk221_component1_neg)

theorem compactSamplesD7Chunk221_component2_pos : compactSamplesD7Chunk221.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk221_component2_neg : compactSamplesD7Chunk221.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk221_component2 : compactSamplesD7Chunk221.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk221_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk221_component2_neg)

theorem compactSamplesD7Chunk221_component3_pos : compactSamplesD7Chunk221.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk221_component3_neg : compactSamplesD7Chunk221.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk221_component3 : compactSamplesD7Chunk221.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk221_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk221_component3_neg)

theorem compactSamplesD7Chunk221_checked : compactSamplesD7Chunk221.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk221_component0 compactSamplesD7Chunk221_component1 compactSamplesD7Chunk221_component2 compactSamplesD7Chunk221_component3

def compactSamplesD7Chunk222 : List (CompactSampleData 7) := [
  ⟨⟨![14634, 14877, 15090, 15678, 15840, 16722, 18759], 31⟩, ⟨⟨29610000000, 29640000000⟩, ⟨30853333320, 30955555450⟩, ⟨29760000000, 29650000000⟩, ⟨29760000000, 28863254142⟩⟩⟩]

theorem compactSamplesD7Chunk222_component0_pos : compactSamplesD7Chunk222.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk222_component0_neg : compactSamplesD7Chunk222.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk222_component0 : compactSamplesD7Chunk222.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk222_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk222_component0_neg)

theorem compactSamplesD7Chunk222_component1_pos : compactSamplesD7Chunk222.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk222_component1_neg : compactSamplesD7Chunk222.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk222_component1 : compactSamplesD7Chunk222.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk222_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk222_component1_neg)

theorem compactSamplesD7Chunk222_component2_pos : compactSamplesD7Chunk222.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk222_component2_neg : compactSamplesD7Chunk222.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk222_component2 : compactSamplesD7Chunk222.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk222_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk222_component2_neg)

theorem compactSamplesD7Chunk222_component3_pos : compactSamplesD7Chunk222.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk222_component3_neg : compactSamplesD7Chunk222.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk222_component3 : compactSamplesD7Chunk222.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk222_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk222_component3_neg)

theorem compactSamplesD7Chunk222_checked : compactSamplesD7Chunk222.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk222_component0 compactSamplesD7Chunk222_component1 compactSamplesD7Chunk222_component2 compactSamplesD7Chunk222_component3

end Goldbach.DS6.Finite
