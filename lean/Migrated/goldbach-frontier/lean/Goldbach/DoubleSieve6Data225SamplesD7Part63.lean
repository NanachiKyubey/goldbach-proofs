import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk125 : List (CompactSampleData 7) := [
  ⟨⟨![7930, 8487, 8496, 8502, 9068, 9077, 9640], 17⟩, ⟨⟨29520000000, 29640000000⟩, ⟨30613333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28893016038⟩⟩⟩]

theorem compactSamplesD7Chunk125_component0_pos : compactSamplesD7Chunk125.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk125_component0_neg : compactSamplesD7Chunk125.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk125_component0 : compactSamplesD7Chunk125.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk125_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk125_component0_neg)

theorem compactSamplesD7Chunk125_component1_pos : compactSamplesD7Chunk125.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk125_component1_neg : compactSamplesD7Chunk125.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk125_component1 : compactSamplesD7Chunk125.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk125_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk125_component1_neg)

theorem compactSamplesD7Chunk125_component2_pos : compactSamplesD7Chunk125.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk125_component2_neg : compactSamplesD7Chunk125.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk125_component2 : compactSamplesD7Chunk125.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk125_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk125_component2_neg)

theorem compactSamplesD7Chunk125_component3_pos : compactSamplesD7Chunk125.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk125_component3_neg : compactSamplesD7Chunk125.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk125_component3 : compactSamplesD7Chunk125.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk125_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk125_component3_neg)

theorem compactSamplesD7Chunk125_checked : compactSamplesD7Chunk125.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk125_component0 compactSamplesD7Chunk125_component1 compactSamplesD7Chunk125_component2 compactSamplesD7Chunk125_component3

def compactSamplesD7Chunk126 : List (CompactSampleData 7) := [
  ⟨⟨![7921, 8478, 8487, 8511, 9077, 9086, 9640], 17⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30644444432, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28888571594⟩⟩⟩]

theorem compactSamplesD7Chunk126_component0_pos : compactSamplesD7Chunk126.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk126_component0_neg : compactSamplesD7Chunk126.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk126_component0 : compactSamplesD7Chunk126.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk126_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk126_component0_neg)

theorem compactSamplesD7Chunk126_component1_pos : compactSamplesD7Chunk126.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk126_component1_neg : compactSamplesD7Chunk126.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk126_component1 : compactSamplesD7Chunk126.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk126_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk126_component1_neg)

theorem compactSamplesD7Chunk126_component2_pos : compactSamplesD7Chunk126.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk126_component2_neg : compactSamplesD7Chunk126.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk126_component2 : compactSamplesD7Chunk126.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk126_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk126_component2_neg)

theorem compactSamplesD7Chunk126_component3_pos : compactSamplesD7Chunk126.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk126_component3_neg : compactSamplesD7Chunk126.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk126_component3 : compactSamplesD7Chunk126.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk126_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk126_component3_neg)

theorem compactSamplesD7Chunk126_checked : compactSamplesD7Chunk126.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk126_component0 compactSamplesD7Chunk126_component1 compactSamplesD7Chunk126_component2 compactSamplesD7Chunk126_component3

end Goldbach.DS6.Finite
