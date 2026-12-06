import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk171 : List (CompactSampleData 6) := [
  ⟨⟨![7078, 7218, 7302, 7683, 8583, 8936], 13⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7190000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![11990, 12158, 12368, 13532, 14453, 14699], 22⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7190000000⟩, ⟨7200000000, 7088888922⟩⟩⟩]

theorem compactSamplesD6Chunk171_component0_pos : compactSamplesD6Chunk171.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk171_component0_neg : compactSamplesD6Chunk171.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk171_component0 : compactSamplesD6Chunk171.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk171_component0_pos compactSamplesD6Chunk171_component0_neg

theorem compactSamplesD6Chunk171_component1_pos : compactSamplesD6Chunk171.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk171_component1_neg : compactSamplesD6Chunk171.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk171_component1 : compactSamplesD6Chunk171.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk171_component1_pos compactSamplesD6Chunk171_component1_neg

theorem compactSamplesD6Chunk171_component2_pos : compactSamplesD6Chunk171.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk171_component2_neg : compactSamplesD6Chunk171.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk171_component2 : compactSamplesD6Chunk171.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk171_component2_pos compactSamplesD6Chunk171_component2_neg

theorem compactSamplesD6Chunk171_component3_pos : compactSamplesD6Chunk171.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk171_component3_neg : compactSamplesD6Chunk171.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk171_component3 : compactSamplesD6Chunk171.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk171_component3_pos compactSamplesD6Chunk171_component3_neg

theorem compactSamplesD6Chunk171_checked : compactSamplesD6Chunk171.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk171_component0 compactSamplesD6Chunk171_component1 compactSamplesD6Chunk171_component2 compactSamplesD6Chunk171_component3

def compactSamplesD6Chunk172 : List (CompactSampleData 6) := [
  ⟨⟨![6540, 6596, 6764, 7126, 7794, 8380], 12⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7190000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![6540, 6624, 6750, 7003, 7425, 8858], 12⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7190000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk172_component0_pos : compactSamplesD6Chunk172.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk172_component0_neg : compactSamplesD6Chunk172.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk172_component0 : compactSamplesD6Chunk172.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk172_component0_pos compactSamplesD6Chunk172_component0_neg

theorem compactSamplesD6Chunk172_component1_pos : compactSamplesD6Chunk172.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk172_component1_neg : compactSamplesD6Chunk172.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk172_component1 : compactSamplesD6Chunk172.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk172_component1_pos compactSamplesD6Chunk172_component1_neg

theorem compactSamplesD6Chunk172_component2_pos : compactSamplesD6Chunk172.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk172_component2_neg : compactSamplesD6Chunk172.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk172_component2 : compactSamplesD6Chunk172.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk172_component2_pos compactSamplesD6Chunk172_component2_neg

theorem compactSamplesD6Chunk172_component3_pos : compactSamplesD6Chunk172.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk172_component3_neg : compactSamplesD6Chunk172.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk172_component3 : compactSamplesD6Chunk172.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk172_component3_pos compactSamplesD6Chunk172_component3_neg

theorem compactSamplesD6Chunk172_checked : compactSamplesD6Chunk172.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk172_component0 compactSamplesD6Chunk172_component1 compactSamplesD6Chunk172_component2 compactSamplesD6Chunk172_component3

end Goldbach.DS6.Finite
