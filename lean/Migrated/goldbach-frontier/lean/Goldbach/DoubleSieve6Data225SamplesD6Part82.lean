import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk163 : List (CompactSampleData 6) := [
  ⟨⟨![7791, 8776, 9000, 9435, 10477, 12121], 16⟩, ⟨⟨7110000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![8858, 9936, 10104, 10446, 11432, 14024], 18⟩, ⟨⟨7110000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk163_component0_pos : compactSamplesD6Chunk163.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk163_component0_neg : compactSamplesD6Chunk163.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk163_component0 : compactSamplesD6Chunk163.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk163_component0_pos compactSamplesD6Chunk163_component0_neg

theorem compactSamplesD6Chunk163_component1_pos : compactSamplesD6Chunk163.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk163_component1_neg : compactSamplesD6Chunk163.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk163_component1 : compactSamplesD6Chunk163.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk163_component1_pos compactSamplesD6Chunk163_component1_neg

theorem compactSamplesD6Chunk163_component2_pos : compactSamplesD6Chunk163.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk163_component2_neg : compactSamplesD6Chunk163.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk163_component2 : compactSamplesD6Chunk163.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk163_component2_pos compactSamplesD6Chunk163_component2_neg

theorem compactSamplesD6Chunk163_component3_pos : compactSamplesD6Chunk163.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk163_component3_neg : compactSamplesD6Chunk163.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk163_component3 : compactSamplesD6Chunk163.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk163_component3_pos compactSamplesD6Chunk163_component3_neg

theorem compactSamplesD6Chunk163_checked : compactSamplesD6Chunk163.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk163_component0 compactSamplesD6Chunk163_component1 compactSamplesD6Chunk163_component2 compactSamplesD6Chunk163_component3

def compactSamplesD6Chunk164 : List (CompactSampleData 6) := [
  ⟨⟨![13061, 14065, 14628, 17124, 17785, 20537], 27⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7200000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![18632, 19442, 20510, 24590, 26143, 27483], 38⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7200000000, 7200000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

theorem compactSamplesD6Chunk164_component0_pos : compactSamplesD6Chunk164.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk164_component0_neg : compactSamplesD6Chunk164.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk164_component0 : compactSamplesD6Chunk164.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk164_component0_pos compactSamplesD6Chunk164_component0_neg

theorem compactSamplesD6Chunk164_component1_pos : compactSamplesD6Chunk164.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk164_component1_neg : compactSamplesD6Chunk164.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk164_component1 : compactSamplesD6Chunk164.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk164_component1_pos compactSamplesD6Chunk164_component1_neg

theorem compactSamplesD6Chunk164_component2_pos : compactSamplesD6Chunk164.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk164_component2_neg : compactSamplesD6Chunk164.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk164_component2 : compactSamplesD6Chunk164.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk164_component2_pos compactSamplesD6Chunk164_component2_neg

theorem compactSamplesD6Chunk164_component3_pos : compactSamplesD6Chunk164.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk164_component3_neg : compactSamplesD6Chunk164.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk164_component3 : compactSamplesD6Chunk164.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk164_component3_pos compactSamplesD6Chunk164_component3_neg

theorem compactSamplesD6Chunk164_checked : compactSamplesD6Chunk164.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk164_component0 compactSamplesD6Chunk164_component1 compactSamplesD6Chunk164_component2 compactSamplesD6Chunk164_component3

end Goldbach.DS6.Finite
