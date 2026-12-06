import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk163 : List (CompactSampleData 7) := [
  ⟨⟨![20649, 20798, 21091, 22436, 22524, 22726, 24576], 43⟩, ⟨⟨29760000000, 29640000000⟩, ⟨30844444432, 30955555450⟩, ⟨29760000000, 29490000000⟩, ⟨29760000000, 28863770014⟩⟩⟩]

theorem compactSamplesD7Chunk163_component0_pos : compactSamplesD7Chunk163.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk163_component0_neg : compactSamplesD7Chunk163.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk163_component0 : compactSamplesD7Chunk163.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk163_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk163_component0_neg)

theorem compactSamplesD7Chunk163_component1_pos : compactSamplesD7Chunk163.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk163_component1_neg : compactSamplesD7Chunk163.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk163_component1 : compactSamplesD7Chunk163.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk163_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk163_component1_neg)

theorem compactSamplesD7Chunk163_component2_pos : compactSamplesD7Chunk163.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk163_component2_neg : compactSamplesD7Chunk163.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk163_component2 : compactSamplesD7Chunk163.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk163_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk163_component2_neg)

theorem compactSamplesD7Chunk163_component3_pos : compactSamplesD7Chunk163.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk163_component3_neg : compactSamplesD7Chunk163.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk163_component3 : compactSamplesD7Chunk163.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk163_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk163_component3_neg)

theorem compactSamplesD7Chunk163_checked : compactSamplesD7Chunk163.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk163_component0 compactSamplesD7Chunk163_component1 compactSamplesD7Chunk163_component2 compactSamplesD7Chunk163_component3

def compactSamplesD7Chunk164 : List (CompactSampleData 7) := [
  ⟨⟨![14621, 14781, 14985, 15291, 15393, 15597, 17332], 30⟩, ⟨⟨29760000000, 29640000000⟩, ⟨30853333320, 30955555450⟩, ⟨29760000000, 29500000000⟩, ⟨29760000000, 28863254142⟩⟩⟩]

theorem compactSamplesD7Chunk164_component0_pos : compactSamplesD7Chunk164.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk164_component0_neg : compactSamplesD7Chunk164.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk164_component0 : compactSamplesD7Chunk164.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk164_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk164_component0_neg)

theorem compactSamplesD7Chunk164_component1_pos : compactSamplesD7Chunk164.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk164_component1_neg : compactSamplesD7Chunk164.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk164_component1 : compactSamplesD7Chunk164.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk164_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk164_component1_neg)

theorem compactSamplesD7Chunk164_component2_pos : compactSamplesD7Chunk164.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk164_component2_neg : compactSamplesD7Chunk164.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk164_component2 : compactSamplesD7Chunk164.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk164_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk164_component2_neg)

theorem compactSamplesD7Chunk164_component3_pos : compactSamplesD7Chunk164.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk164_component3_neg : compactSamplesD7Chunk164.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk164_component3 : compactSamplesD7Chunk164.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk164_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk164_component3_neg)

theorem compactSamplesD7Chunk164_checked : compactSamplesD7Chunk164.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk164_component0 compactSamplesD7Chunk164_component1 compactSamplesD7Chunk164_component2 compactSamplesD7Chunk164_component3

end Goldbach.DS6.Finite
