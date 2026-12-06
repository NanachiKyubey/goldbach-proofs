import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk179 : List (CompactSampleData 7) := [
  ⟨⟨![12264, 12691, 12857, 12949, 13576, 14381, 14882], 26⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

theorem compactSamplesD7Chunk179_component0_pos : compactSamplesD7Chunk179.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk179_component0_neg : compactSamplesD7Chunk179.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk179_component0 : compactSamplesD7Chunk179.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk179_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk179_component0_neg)

theorem compactSamplesD7Chunk179_component1_pos : compactSamplesD7Chunk179.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk179_component1_neg : compactSamplesD7Chunk179.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk179_component1 : compactSamplesD7Chunk179.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk179_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk179_component1_neg)

theorem compactSamplesD7Chunk179_component2_pos : compactSamplesD7Chunk179.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk179_component2_neg : compactSamplesD7Chunk179.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk179_component2 : compactSamplesD7Chunk179.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk179_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk179_component2_neg)

theorem compactSamplesD7Chunk179_component3_pos : compactSamplesD7Chunk179.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk179_component3_neg : compactSamplesD7Chunk179.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk179_component3 : compactSamplesD7Chunk179.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk179_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk179_component3_neg)

theorem compactSamplesD7Chunk179_checked : compactSamplesD7Chunk179.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk179_component0 compactSamplesD7Chunk179_component1 compactSamplesD7Chunk179_component2 compactSamplesD7Chunk179_component3

def compactSamplesD7Chunk180 : List (CompactSampleData 7) := [
  ⟨⟨![21068, 21453, 21912, 22082, 22564, 24039, 25282], 44⟩, ⟨⟨29550000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29630000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

theorem compactSamplesD7Chunk180_component0_pos : compactSamplesD7Chunk180.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk180_component0_neg : compactSamplesD7Chunk180.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk180_component0 : compactSamplesD7Chunk180.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk180_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk180_component0_neg)

theorem compactSamplesD7Chunk180_component1_pos : compactSamplesD7Chunk180.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk180_component1_neg : compactSamplesD7Chunk180.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk180_component1 : compactSamplesD7Chunk180.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk180_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk180_component1_neg)

theorem compactSamplesD7Chunk180_component2_pos : compactSamplesD7Chunk180.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk180_component2_neg : compactSamplesD7Chunk180.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk180_component2 : compactSamplesD7Chunk180.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk180_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk180_component2_neg)

theorem compactSamplesD7Chunk180_component3_pos : compactSamplesD7Chunk180.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk180_component3_neg : compactSamplesD7Chunk180.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk180_component3 : compactSamplesD7Chunk180.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk180_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk180_component3_neg)

theorem compactSamplesD7Chunk180_checked : compactSamplesD7Chunk180.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk180_component0 compactSamplesD7Chunk180_component1 compactSamplesD7Chunk180_component2 compactSamplesD7Chunk180_component3

end Goldbach.DS6.Finite
