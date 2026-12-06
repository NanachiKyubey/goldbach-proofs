import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk173 : List (CompactSampleData 6) := [
  ⟨⟨![4374, 4486, 4500, 4556, 5428, 5456], 8⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7200000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![7134, 7274, 7302, 7669, 8541, 8880], 13⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7200000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

theorem compactSamplesD6Chunk173_component0_pos : compactSamplesD6Chunk173.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk173_component0_neg : compactSamplesD6Chunk173.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk173_component0 : compactSamplesD6Chunk173.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk173_component0_pos compactSamplesD6Chunk173_component0_neg

theorem compactSamplesD6Chunk173_component1_pos : compactSamplesD6Chunk173.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk173_component1_neg : compactSamplesD6Chunk173.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk173_component1 : compactSamplesD6Chunk173.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk173_component1_pos compactSamplesD6Chunk173_component1_neg

theorem compactSamplesD6Chunk173_component2_pos : compactSamplesD6Chunk173.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk173_component2_neg : compactSamplesD6Chunk173.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk173_component2 : compactSamplesD6Chunk173.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk173_component2_pos compactSamplesD6Chunk173_component2_neg

theorem compactSamplesD6Chunk173_component3_pos : compactSamplesD6Chunk173.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk173_component3_neg : compactSamplesD6Chunk173.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk173_component3 : compactSamplesD6Chunk173.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk173_component3_pos compactSamplesD6Chunk173_component3_neg

theorem compactSamplesD6Chunk173_checked : compactSamplesD6Chunk173.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk173_component0 compactSamplesD6Chunk173_component1 compactSamplesD6Chunk173_component2 compactSamplesD6Chunk173_component3

def compactSamplesD6Chunk174 : List (CompactSampleData 6) := [
  ⟨⟨![10998, 11166, 11236, 12194, 13087, 13319], 20⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7200000000⟩, ⟨7200000000, 7088888922⟩⟩⟩,
  ⟨⟨![5520, 5576, 5632, 5929, 6467, 6876], 10⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7200000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

theorem compactSamplesD6Chunk174_component0_pos : compactSamplesD6Chunk174.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk174_component0_neg : compactSamplesD6Chunk174.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk174_component0 : compactSamplesD6Chunk174.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk174_component0_pos compactSamplesD6Chunk174_component0_neg

theorem compactSamplesD6Chunk174_component1_pos : compactSamplesD6Chunk174.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk174_component1_neg : compactSamplesD6Chunk174.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk174_component1 : compactSamplesD6Chunk174.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk174_component1_pos compactSamplesD6Chunk174_component1_neg

theorem compactSamplesD6Chunk174_component2_pos : compactSamplesD6Chunk174.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk174_component2_neg : compactSamplesD6Chunk174.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk174_component2 : compactSamplesD6Chunk174.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk174_component2_pos compactSamplesD6Chunk174_component2_neg

theorem compactSamplesD6Chunk174_component3_pos : compactSamplesD6Chunk174.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk174_component3_neg : compactSamplesD6Chunk174.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk174_component3 : compactSamplesD6Chunk174.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk174_component3_pos compactSamplesD6Chunk174_component3_neg

theorem compactSamplesD6Chunk174_checked : compactSamplesD6Chunk174.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk174_component0 compactSamplesD6Chunk174_component1 compactSamplesD6Chunk174_component2 compactSamplesD6Chunk174_component3

end Goldbach.DS6.Finite
