import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk227 : List (CompactSampleData 7) := [
  ⟨⟨![13205, 13536, 13654, 13867, 14029, 14920, 17589], 28⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29710000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

theorem compactSamplesD7Chunk227_component0_pos : compactSamplesD7Chunk227.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk227_component0_neg : compactSamplesD7Chunk227.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk227_component0 : compactSamplesD7Chunk227.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk227_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk227_component0_neg)

theorem compactSamplesD7Chunk227_component1_pos : compactSamplesD7Chunk227.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk227_component1_neg : compactSamplesD7Chunk227.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk227_component1 : compactSamplesD7Chunk227.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk227_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk227_component1_neg)

theorem compactSamplesD7Chunk227_component2_pos : compactSamplesD7Chunk227.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk227_component2_neg : compactSamplesD7Chunk227.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk227_component2 : compactSamplesD7Chunk227.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk227_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk227_component2_neg)

theorem compactSamplesD7Chunk227_component3_pos : compactSamplesD7Chunk227.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk227_component3_neg : compactSamplesD7Chunk227.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk227_component3 : compactSamplesD7Chunk227.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk227_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk227_component3_neg)

theorem compactSamplesD7Chunk227_checked : compactSamplesD7Chunk227.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk227_component0 compactSamplesD7Chunk227_component1 compactSamplesD7Chunk227_component2 compactSamplesD7Chunk227_component3

def compactSamplesD7Chunk228 : List (CompactSampleData 7) := [
  ⟨⟨![12277, 12490, 12608, 12821, 12983, 13744, 16677], 26⟩, ⟨⟨29540000000, 29640000000⟩, ⟨30933333320, 30955555450⟩, ⟨29760000000, 29760000000⟩, ⟨29760000000, 28853333510⟩⟩⟩]

theorem compactSamplesD7Chunk228_component0_pos : compactSamplesD7Chunk228.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk228_component0_neg : compactSamplesD7Chunk228.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk228_component0 : compactSamplesD7Chunk228.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk228_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk228_component0_neg)

theorem compactSamplesD7Chunk228_component1_pos : compactSamplesD7Chunk228.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk228_component1_neg : compactSamplesD7Chunk228.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk228_component1 : compactSamplesD7Chunk228.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk228_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk228_component1_neg)

theorem compactSamplesD7Chunk228_component2_pos : compactSamplesD7Chunk228.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk228_component2_neg : compactSamplesD7Chunk228.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk228_component2 : compactSamplesD7Chunk228.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk228_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk228_component2_neg)

theorem compactSamplesD7Chunk228_component3_pos : compactSamplesD7Chunk228.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk228_component3_neg : compactSamplesD7Chunk228.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk228_component3 : compactSamplesD7Chunk228.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk228_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk228_component3_neg)

theorem compactSamplesD7Chunk228_checked : compactSamplesD7Chunk228.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk228_component0 compactSamplesD7Chunk228_component1 compactSamplesD7Chunk228_component2 compactSamplesD7Chunk228_component3

end Goldbach.DS6.Finite
