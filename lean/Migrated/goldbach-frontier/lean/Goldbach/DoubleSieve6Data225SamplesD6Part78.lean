import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk155 : List (CompactSampleData 6) := [
  ⟨⟨![10582, 11054, 11430, 12061, 15019, 15454], 21⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7130000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![12757, 13063, 13564, 14445, 17951, 18220], 25⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7130000000⟩, ⟨7200000000, 7088888922⟩⟩⟩]

theorem compactSamplesD6Chunk155_component0_pos : compactSamplesD6Chunk155.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk155_component0_neg : compactSamplesD6Chunk155.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk155_component0 : compactSamplesD6Chunk155.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk155_component0_pos compactSamplesD6Chunk155_component0_neg

theorem compactSamplesD6Chunk155_component1_pos : compactSamplesD6Chunk155.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk155_component1_neg : compactSamplesD6Chunk155.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk155_component1 : compactSamplesD6Chunk155.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk155_component1_pos compactSamplesD6Chunk155_component1_neg

theorem compactSamplesD6Chunk155_component2_pos : compactSamplesD6Chunk155.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk155_component2_neg : compactSamplesD6Chunk155.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk155_component2 : compactSamplesD6Chunk155.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk155_component2_pos compactSamplesD6Chunk155_component2_neg

theorem compactSamplesD6Chunk155_component3_pos : compactSamplesD6Chunk155.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk155_component3_neg : compactSamplesD6Chunk155.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk155_component3 : compactSamplesD6Chunk155.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk155_component3_pos compactSamplesD6Chunk155_component3_neg

theorem compactSamplesD6Chunk155_checked : compactSamplesD6Chunk155.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk155_component0 compactSamplesD6Chunk155_component1 compactSamplesD6Chunk155_component2 compactSamplesD6Chunk155_component3

def compactSamplesD6Chunk156 : List (CompactSampleData 6) := [
  ⟨⟨![7636, 7830, 8248, 8610, 10351, 11325], 15⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7130000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![10234, 10474, 10892, 11486, 12734, 16180], 20⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7130000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk156_component0_pos : compactSamplesD6Chunk156.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk156_component0_neg : compactSamplesD6Chunk156.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk156_component0 : compactSamplesD6Chunk156.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk156_component0_pos compactSamplesD6Chunk156_component0_neg

theorem compactSamplesD6Chunk156_component1_pos : compactSamplesD6Chunk156.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk156_component1_neg : compactSamplesD6Chunk156.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk156_component1 : compactSamplesD6Chunk156.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk156_component1_pos compactSamplesD6Chunk156_component1_neg

theorem compactSamplesD6Chunk156_component2_pos : compactSamplesD6Chunk156.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk156_component2_neg : compactSamplesD6Chunk156.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk156_component2 : compactSamplesD6Chunk156.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk156_component2_pos compactSamplesD6Chunk156_component2_neg

theorem compactSamplesD6Chunk156_component3_pos : compactSamplesD6Chunk156.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk156_component3_neg : compactSamplesD6Chunk156.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk156_component3 : compactSamplesD6Chunk156.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk156_component3_pos compactSamplesD6Chunk156_component3_neg

theorem compactSamplesD6Chunk156_checked : compactSamplesD6Chunk156.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk156_component0 compactSamplesD6Chunk156_component1 compactSamplesD6Chunk156_component2 compactSamplesD6Chunk156_component3

end Goldbach.DS6.Finite
