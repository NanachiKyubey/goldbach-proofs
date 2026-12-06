import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk175 : List (CompactSampleData 7) := [
  ⟨⟨![11353, 11413, 12081, 12201, 12418, 13193, 13741], 24⟩, ⟨⟨29590000000, 29640000000⟩, ⟨30715555544, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28879166834⟩⟩⟩]

theorem compactSamplesD7Chunk175_component0_pos : compactSamplesD7Chunk175.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk175_component0_neg : compactSamplesD7Chunk175.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk175_component0 : compactSamplesD7Chunk175.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk175_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk175_component0_neg)

theorem compactSamplesD7Chunk175_component1_pos : compactSamplesD7Chunk175.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk175_component1_neg : compactSamplesD7Chunk175.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk175_component1 : compactSamplesD7Chunk175.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk175_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk175_component1_neg)

theorem compactSamplesD7Chunk175_component2_pos : compactSamplesD7Chunk175.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk175_component2_neg : compactSamplesD7Chunk175.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk175_component2 : compactSamplesD7Chunk175.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk175_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk175_component2_neg)

theorem compactSamplesD7Chunk175_component3_pos : compactSamplesD7Chunk175.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk175_component3_neg : compactSamplesD7Chunk175.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk175_component3 : compactSamplesD7Chunk175.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk175_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk175_component3_neg)

theorem compactSamplesD7Chunk175_checked : compactSamplesD7Chunk175.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk175_component0 compactSamplesD7Chunk175_component1 compactSamplesD7Chunk175_component2 compactSamplesD7Chunk175_component3

def compactSamplesD7Chunk176 : List (CompactSampleData 7) := [
  ⟨⟨![9340, 9400, 10197, 10317, 10377, 10966, 11403], 20⟩, ⟨⟨29630000000, 29640000000⟩, ⟨30746666656, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28874722390⟩⟩⟩]

theorem compactSamplesD7Chunk176_component0_pos : compactSamplesD7Chunk176.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk176_component0_neg : compactSamplesD7Chunk176.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk176_component0 : compactSamplesD7Chunk176.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk176_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk176_component0_neg)

theorem compactSamplesD7Chunk176_component1_pos : compactSamplesD7Chunk176.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk176_component1_neg : compactSamplesD7Chunk176.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk176_component1 : compactSamplesD7Chunk176.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk176_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk176_component1_neg)

theorem compactSamplesD7Chunk176_component2_pos : compactSamplesD7Chunk176.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk176_component2_neg : compactSamplesD7Chunk176.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk176_component2 : compactSamplesD7Chunk176.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk176_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk176_component2_neg)

theorem compactSamplesD7Chunk176_component3_pos : compactSamplesD7Chunk176.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk176_component3_neg : compactSamplesD7Chunk176.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk176_component3 : compactSamplesD7Chunk176.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk176_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk176_component3_neg)

theorem compactSamplesD7Chunk176_checked : compactSamplesD7Chunk176.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk176_component0 compactSamplesD7Chunk176_component1 compactSamplesD7Chunk176_component2 compactSamplesD7Chunk176_component3

end Goldbach.DS6.Finite
