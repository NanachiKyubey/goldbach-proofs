import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk129 : List (CompactSampleData 6) := [
  ⟨⟨![7544, 7909, 8796, 9441, 9949, 13961], 16⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7102738126⟩⟩⟩,
  ⟨⟨![3781, 3850, 4482, 4936, 5028, 6723], 8⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk129_component0_pos : compactSamplesD6Chunk129.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk129_component0_neg : compactSamplesD6Chunk129.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk129_component0 : compactSamplesD6Chunk129.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk129_component0_pos compactSamplesD6Chunk129_component0_neg

theorem compactSamplesD6Chunk129_component1_pos : compactSamplesD6Chunk129.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk129_component1_neg : compactSamplesD6Chunk129.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk129_component1 : compactSamplesD6Chunk129.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk129_component1_pos compactSamplesD6Chunk129_component1_neg

theorem compactSamplesD6Chunk129_component2_pos : compactSamplesD6Chunk129.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk129_component2_neg : compactSamplesD6Chunk129.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk129_component2 : compactSamplesD6Chunk129.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk129_component2_pos compactSamplesD6Chunk129_component2_neg

theorem compactSamplesD6Chunk129_component3_pos : compactSamplesD6Chunk129.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk129_component3_neg : compactSamplesD6Chunk129.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk129_component3 : compactSamplesD6Chunk129.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk129_component3_pos compactSamplesD6Chunk129_component3_neg

theorem compactSamplesD6Chunk129_checked : compactSamplesD6Chunk129.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk129_component0 compactSamplesD6Chunk129_component1 compactSamplesD6Chunk129_component2 compactSamplesD6Chunk129_component3

def compactSamplesD6Chunk130 : List (CompactSampleData 6) := [
  ⟨⟨![10207, 10664, 11440, 12377, 12760, 18152], 21⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7140000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![6073, 6313, 6550, 6875, 7055, 10334], 12⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7110000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk130_component0_pos : compactSamplesD6Chunk130.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk130_component0_neg : compactSamplesD6Chunk130.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk130_component0 : compactSamplesD6Chunk130.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk130_component0_pos compactSamplesD6Chunk130_component0_neg

theorem compactSamplesD6Chunk130_component1_pos : compactSamplesD6Chunk130.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk130_component1_neg : compactSamplesD6Chunk130.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk130_component1 : compactSamplesD6Chunk130.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk130_component1_pos compactSamplesD6Chunk130_component1_neg

theorem compactSamplesD6Chunk130_component2_pos : compactSamplesD6Chunk130.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk130_component2_neg : compactSamplesD6Chunk130.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk130_component2 : compactSamplesD6Chunk130.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk130_component2_pos compactSamplesD6Chunk130_component2_neg

theorem compactSamplesD6Chunk130_component3_pos : compactSamplesD6Chunk130.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk130_component3_neg : compactSamplesD6Chunk130.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk130_component3 : compactSamplesD6Chunk130.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk130_component3_pos compactSamplesD6Chunk130_component3_neg

theorem compactSamplesD6Chunk130_checked : compactSamplesD6Chunk130.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk130_component0 compactSamplesD6Chunk130_component1 compactSamplesD6Chunk130_component2 compactSamplesD6Chunk130_component3

end Goldbach.DS6.Finite
