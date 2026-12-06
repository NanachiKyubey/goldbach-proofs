import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk151 : List (CompactSampleData 7) := [
  ⟨⟨![12854, 13368, 13600, 13716, 13948, 14274, 15440], 27⟩, ⟨⟨29680000000, 29640000000⟩, ⟨30773333320, 30955555450⟩, ⟨29760000000, 29540000000⟩, ⟨29760000000, 28873174774⟩⟩⟩]

theorem compactSamplesD7Chunk151_component0_pos : compactSamplesD7Chunk151.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk151_component0_neg : compactSamplesD7Chunk151.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk151_component0 : compactSamplesD7Chunk151.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk151_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk151_component0_neg)

theorem compactSamplesD7Chunk151_component1_pos : compactSamplesD7Chunk151.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk151_component1_neg : compactSamplesD7Chunk151.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk151_component1 : compactSamplesD7Chunk151.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk151_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk151_component1_neg)

theorem compactSamplesD7Chunk151_component2_pos : compactSamplesD7Chunk151.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk151_component2_neg : compactSamplesD7Chunk151.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk151_component2 : compactSamplesD7Chunk151.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk151_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk151_component2_neg)

theorem compactSamplesD7Chunk151_component3_pos : compactSamplesD7Chunk151.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk151_component3_neg : compactSamplesD7Chunk151.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk151_component3 : compactSamplesD7Chunk151.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk151_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk151_component3_neg)

theorem compactSamplesD7Chunk151_checked : compactSamplesD7Chunk151.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk151_component0 compactSamplesD7Chunk151_component1 compactSamplesD7Chunk151_component2 compactSamplesD7Chunk151_component3

def compactSamplesD7Chunk152 : List (CompactSampleData 7) := [
  ⟨⟨![25593, 26106, 26300, 26522, 27882, 28291, 30106], 53⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

theorem compactSamplesD7Chunk152_component0_pos : compactSamplesD7Chunk152.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk152_component0_neg : compactSamplesD7Chunk152.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk152_component0 : compactSamplesD7Chunk152.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk152_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk152_component0_neg)

theorem compactSamplesD7Chunk152_component1_pos : compactSamplesD7Chunk152.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk152_component1_neg : compactSamplesD7Chunk152.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk152_component1 : compactSamplesD7Chunk152.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk152_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk152_component1_neg)

theorem compactSamplesD7Chunk152_component2_pos : compactSamplesD7Chunk152.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk152_component2_neg : compactSamplesD7Chunk152.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk152_component2 : compactSamplesD7Chunk152.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk152_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk152_component2_neg)

theorem compactSamplesD7Chunk152_component3_pos : compactSamplesD7Chunk152.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk152_component3_neg : compactSamplesD7Chunk152.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk152_component3 : compactSamplesD7Chunk152.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk152_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk152_component3_neg)

theorem compactSamplesD7Chunk152_checked : compactSamplesD7Chunk152.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk152_component0 compactSamplesD7Chunk152_component1 compactSamplesD7Chunk152_component2 compactSamplesD7Chunk152_component3

end Goldbach.DS6.Finite
