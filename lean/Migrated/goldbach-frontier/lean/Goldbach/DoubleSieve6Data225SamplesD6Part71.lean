import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk141 : List (CompactSampleData 6) := [
  ⟨⟨![4714, 4936, 5084, 5808, 6717, 8741], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7219999998, 7180000000⟩, ⟨7200000000, 7098809554⟩⟩⟩,
  ⟨⟨![6718, 6792, 6940, 8072, 9537, 12341], 14⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7599999972⟩, ⟨7219999998, 7200000000⟩, ⟨7200000000, 7094880982⟩⟩⟩]

theorem compactSamplesD6Chunk141_component0_pos : compactSamplesD6Chunk141.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk141_component0_neg : compactSamplesD6Chunk141.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk141_component0 : compactSamplesD6Chunk141.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk141_component0_pos compactSamplesD6Chunk141_component0_neg

theorem compactSamplesD6Chunk141_component1_pos : compactSamplesD6Chunk141.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk141_component1_neg : compactSamplesD6Chunk141.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk141_component1 : compactSamplesD6Chunk141.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk141_component1_pos compactSamplesD6Chunk141_component1_neg

theorem compactSamplesD6Chunk141_component2_pos : compactSamplesD6Chunk141.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk141_component2_neg : compactSamplesD6Chunk141.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk141_component2 : compactSamplesD6Chunk141.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk141_component2_pos compactSamplesD6Chunk141_component2_neg

theorem compactSamplesD6Chunk141_component3_pos : compactSamplesD6Chunk141.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk141_component3_neg : compactSamplesD6Chunk141.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk141_component3 : compactSamplesD6Chunk141.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk141_component3_pos compactSamplesD6Chunk141_component3_neg

theorem compactSamplesD6Chunk141_checked : compactSamplesD6Chunk141.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk141_component0 compactSamplesD6Chunk141_component1 compactSamplesD6Chunk141_component2 compactSamplesD6Chunk141_component3

def compactSamplesD6Chunk142 : List (CompactSampleData 6) := [
  ⟨⟨![4788, 4936, 5158, 5808, 6643, 8667], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7102738126⟩⟩⟩,
  ⟨⟨![9228, 10071, 10103, 10818, 14058, 14122], 19⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk142_component0_pos : compactSamplesD6Chunk142.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk142_component0_neg : compactSamplesD6Chunk142.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk142_component0 : compactSamplesD6Chunk142.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk142_component0_pos compactSamplesD6Chunk142_component0_neg

theorem compactSamplesD6Chunk142_component1_pos : compactSamplesD6Chunk142.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk142_component1_neg : compactSamplesD6Chunk142.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk142_component1 : compactSamplesD6Chunk142.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk142_component1_pos compactSamplesD6Chunk142_component1_neg

theorem compactSamplesD6Chunk142_component2_pos : compactSamplesD6Chunk142.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk142_component2_neg : compactSamplesD6Chunk142.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk142_component2 : compactSamplesD6Chunk142.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk142_component2_pos compactSamplesD6Chunk142_component2_neg

theorem compactSamplesD6Chunk142_component3_pos : compactSamplesD6Chunk142.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk142_component3_neg : compactSamplesD6Chunk142.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk142_component3 : compactSamplesD6Chunk142.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk142_component3_pos compactSamplesD6Chunk142_component3_neg

theorem compactSamplesD6Chunk142_checked : compactSamplesD6Chunk142.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk142_component0 compactSamplesD6Chunk142_component1 compactSamplesD6Chunk142_component2 compactSamplesD6Chunk142_component3

end Goldbach.DS6.Finite
