import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk161 : List (CompactSampleData 6) := [
  ⟨⟨![12779, 13933, 14372, 15561, 17078, 19877], 26⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7150000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![14972, 16073, 16422, 17682, 19022, 23829], 30⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7150000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk161_component0_pos : compactSamplesD6Chunk161.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk161_component0_neg : compactSamplesD6Chunk161.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk161_component0 : compactSamplesD6Chunk161.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk161_component0_pos compactSamplesD6Chunk161_component0_neg

theorem compactSamplesD6Chunk161_component1_pos : compactSamplesD6Chunk161.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk161_component1_neg : compactSamplesD6Chunk161.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk161_component1 : compactSamplesD6Chunk161.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk161_component1_pos compactSamplesD6Chunk161_component1_neg

theorem compactSamplesD6Chunk161_component2_pos : compactSamplesD6Chunk161.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk161_component2_neg : compactSamplesD6Chunk161.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk161_component2 : compactSamplesD6Chunk161.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk161_component2_pos compactSamplesD6Chunk161_component2_neg

theorem compactSamplesD6Chunk161_component3_pos : compactSamplesD6Chunk161.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk161_component3_neg : compactSamplesD6Chunk161.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk161_component3 : compactSamplesD6Chunk161.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk161_component3_pos compactSamplesD6Chunk161_component3_neg

theorem compactSamplesD6Chunk161_checked : compactSamplesD6Chunk161.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk161_component0 compactSamplesD6Chunk161_component1 compactSamplesD6Chunk161_component2 compactSamplesD6Chunk161_component3

def compactSamplesD6Chunk162 : List (CompactSampleData 6) := [
  ⟨⟨![6792, 7756, 7868, 8220, 9729, 10035], 14⟩, ⟨⟨7110000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![9624, 11040, 11208, 12064, 13256, 14808], 20⟩, ⟨⟨7110000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7160000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

theorem compactSamplesD6Chunk162_component0_pos : compactSamplesD6Chunk162.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk162_component0_neg : compactSamplesD6Chunk162.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk162_component0 : compactSamplesD6Chunk162.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk162_component0_pos compactSamplesD6Chunk162_component0_neg

theorem compactSamplesD6Chunk162_component1_pos : compactSamplesD6Chunk162.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk162_component1_neg : compactSamplesD6Chunk162.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk162_component1 : compactSamplesD6Chunk162.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk162_component1_pos compactSamplesD6Chunk162_component1_neg

theorem compactSamplesD6Chunk162_component2_pos : compactSamplesD6Chunk162.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk162_component2_neg : compactSamplesD6Chunk162.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk162_component2 : compactSamplesD6Chunk162.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk162_component2_pos compactSamplesD6Chunk162_component2_neg

theorem compactSamplesD6Chunk162_component3_pos : compactSamplesD6Chunk162.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk162_component3_neg : compactSamplesD6Chunk162.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk162_component3 : compactSamplesD6Chunk162.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk162_component3_pos compactSamplesD6Chunk162_component3_neg

theorem compactSamplesD6Chunk162_checked : compactSamplesD6Chunk162.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk162_component0 compactSamplesD6Chunk162_component1 compactSamplesD6Chunk162_component2 compactSamplesD6Chunk162_component3

end Goldbach.DS6.Finite
