import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk145 : List (CompactSampleData 7) := [
  ⟨⟨![16749, 17135, 17646, 17757, 18198, 18623, 19892], 35⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30693333320, 30955555450⟩, ⟨29760000000, 29580000000⟩, ⟨29760000000, 28883095406⟩⟩⟩]

theorem compactSamplesD7Chunk145_component0_pos : compactSamplesD7Chunk145.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk145_component0_neg : compactSamplesD7Chunk145.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk145_component0 : compactSamplesD7Chunk145.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk145_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk145_component0_neg)

theorem compactSamplesD7Chunk145_component1_pos : compactSamplesD7Chunk145.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk145_component1_neg : compactSamplesD7Chunk145.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk145_component1 : compactSamplesD7Chunk145.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk145_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk145_component1_neg)

theorem compactSamplesD7Chunk145_component2_pos : compactSamplesD7Chunk145.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk145_component2_neg : compactSamplesD7Chunk145.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk145_component2 : compactSamplesD7Chunk145.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk145_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk145_component2_neg)

theorem compactSamplesD7Chunk145_component3_pos : compactSamplesD7Chunk145.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk145_component3_neg : compactSamplesD7Chunk145.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk145_component3 : compactSamplesD7Chunk145.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk145_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk145_component3_neg)

theorem compactSamplesD7Chunk145_checked : compactSamplesD7Chunk145.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk145_component0 compactSamplesD7Chunk145_component1 compactSamplesD7Chunk145_component2 compactSamplesD7Chunk145_component3

def compactSamplesD7Chunk146 : List (CompactSampleData 7) := [
  ⟨⟨![12244, 12621, 13123, 13280, 13712, 13840, 14780], 26⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

theorem compactSamplesD7Chunk146_component0_pos : compactSamplesD7Chunk146.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk146_component0_neg : compactSamplesD7Chunk146.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk146_component0 : compactSamplesD7Chunk146.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk146_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk146_component0_neg)

theorem compactSamplesD7Chunk146_component1_pos : compactSamplesD7Chunk146.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk146_component1_neg : compactSamplesD7Chunk146.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk146_component1 : compactSamplesD7Chunk146.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk146_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk146_component1_neg)

theorem compactSamplesD7Chunk146_component2_pos : compactSamplesD7Chunk146.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk146_component2_neg : compactSamplesD7Chunk146.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk146_component2 : compactSamplesD7Chunk146.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk146_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk146_component2_neg)

theorem compactSamplesD7Chunk146_component3_pos : compactSamplesD7Chunk146.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk146_component3_neg : compactSamplesD7Chunk146.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk146_component3 : compactSamplesD7Chunk146.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk146_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk146_component3_neg)

theorem compactSamplesD7Chunk146_checked : compactSamplesD7Chunk146.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk146_component0 compactSamplesD7Chunk146_component1 compactSamplesD7Chunk146_component2 compactSamplesD7Chunk146_component3

end Goldbach.DS6.Finite
