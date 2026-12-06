import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk099 : List (CompactSampleData 6) := [
  ⟨⟨![9304, 9350, 9442, 10010, 10846, 19448], 19⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9603333334, 9421547676⟩⟩⟩,
  ⟨⟨![4324, 4361, 4472, 4546, 5168, 9529], 9⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9580000000⟩, ⟨9603333334, 9400357196⟩⟩⟩]

theorem compactSamplesD6Chunk099_component0_pos : compactSamplesD6Chunk099.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk099_component0_neg : compactSamplesD6Chunk099.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk099_component0 : compactSamplesD6Chunk099.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk099_component0_pos compactSamplesD6Chunk099_component0_neg

theorem compactSamplesD6Chunk099_component1_pos : compactSamplesD6Chunk099.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk099_component1_neg : compactSamplesD6Chunk099.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk099_component1 : compactSamplesD6Chunk099.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk099_component1_pos compactSamplesD6Chunk099_component1_neg

theorem compactSamplesD6Chunk099_component2_pos : compactSamplesD6Chunk099.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk099_component2_neg : compactSamplesD6Chunk099.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk099_component2 : compactSamplesD6Chunk099.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk099_component2_pos compactSamplesD6Chunk099_component2_neg

theorem compactSamplesD6Chunk099_component3_pos : compactSamplesD6Chunk099.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk099_component3_neg : compactSamplesD6Chunk099.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk099_component3 : compactSamplesD6Chunk099.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk099_component3_pos compactSamplesD6Chunk099_component3_neg

theorem compactSamplesD6Chunk099_checked : compactSamplesD6Chunk099.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk099_component0 compactSamplesD6Chunk099_component1 compactSamplesD6Chunk099_component2 compactSamplesD6Chunk099_component3

def compactSamplesD6Chunk100 : List (CompactSampleData 6) := [
  ⟨⟨![9720, 9952, 10252, 10484, 11504, 20088], 20⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9500000000⟩, ⟨9603333334, 9442738156⟩⟩⟩,
  ⟨⟨![5326, 5363, 5400, 5474, 6300, 11737], 11⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9389761956⟩⟩⟩]

theorem compactSamplesD6Chunk100_component0_pos : compactSamplesD6Chunk100.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk100_component0_neg : compactSamplesD6Chunk100.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk100_component0 : compactSamplesD6Chunk100.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk100_component0_pos compactSamplesD6Chunk100_component0_neg

theorem compactSamplesD6Chunk100_component1_pos : compactSamplesD6Chunk100.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk100_component1_neg : compactSamplesD6Chunk100.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk100_component1 : compactSamplesD6Chunk100.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk100_component1_pos compactSamplesD6Chunk100_component1_neg

theorem compactSamplesD6Chunk100_component2_pos : compactSamplesD6Chunk100.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk100_component2_neg : compactSamplesD6Chunk100.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk100_component2 : compactSamplesD6Chunk100.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk100_component2_pos compactSamplesD6Chunk100_component2_neg

theorem compactSamplesD6Chunk100_component3_pos : compactSamplesD6Chunk100.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk100_component3_neg : compactSamplesD6Chunk100.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk100_component3 : compactSamplesD6Chunk100.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk100_component3_pos compactSamplesD6Chunk100_component3_neg

theorem compactSamplesD6Chunk100_checked : compactSamplesD6Chunk100.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk100_component0 compactSamplesD6Chunk100_component1 compactSamplesD6Chunk100_component2 compactSamplesD6Chunk100_component3

end Goldbach.DS6.Finite
