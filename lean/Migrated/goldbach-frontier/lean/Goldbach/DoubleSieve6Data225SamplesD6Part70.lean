import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk139 : List (CompactSampleData 6) := [
  ⟨⟨![4709, 5219, 5288, 5706, 7516, 7562], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7098293682⟩⟩⟩,
  ⟨⟨![6639, 7149, 7329, 8044, 10397, 10842], 14⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7206666666, 7160000000⟩, ⟨7200000000, 7093849238⟩⟩⟩]

theorem compactSamplesD6Chunk139_component0_pos : compactSamplesD6Chunk139.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk139_component0_neg : compactSamplesD6Chunk139.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk139_component0 : compactSamplesD6Chunk139.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk139_component0_pos compactSamplesD6Chunk139_component0_neg

theorem compactSamplesD6Chunk139_component1_pos : compactSamplesD6Chunk139.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk139_component1_neg : compactSamplesD6Chunk139.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk139_component1 : compactSamplesD6Chunk139.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk139_component1_pos compactSamplesD6Chunk139_component1_neg

theorem compactSamplesD6Chunk139_component2_pos : compactSamplesD6Chunk139.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk139_component2_neg : compactSamplesD6Chunk139.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk139_component2 : compactSamplesD6Chunk139.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk139_component2_pos compactSamplesD6Chunk139_component2_neg

theorem compactSamplesD6Chunk139_component3_pos : compactSamplesD6Chunk139.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk139_component3_neg : compactSamplesD6Chunk139.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk139_component3 : compactSamplesD6Chunk139.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk139_component3_pos compactSamplesD6Chunk139_component3_neg

theorem compactSamplesD6Chunk139_checked : compactSamplesD6Chunk139.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk139_component0 compactSamplesD6Chunk139_component1 compactSamplesD6Chunk139_component2 compactSamplesD6Chunk139_component3

def compactSamplesD6Chunk140 : List (CompactSampleData 6) := [
  ⟨⟨![8142, 8504, 8795, 9816, 12823, 13120], 17⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7200000000, 7160000000⟩, ⟨7200000000, 7089404794⟩⟩⟩,
  ⟨⟨![3359, 3433, 3655, 4036, 5020, 5697], 7⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7098293682⟩⟩⟩]

theorem compactSamplesD6Chunk140_component0_pos : compactSamplesD6Chunk140.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk140_component0_neg : compactSamplesD6Chunk140.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk140_component0 : compactSamplesD6Chunk140.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk140_component0_pos compactSamplesD6Chunk140_component0_neg

theorem compactSamplesD6Chunk140_component1_pos : compactSamplesD6Chunk140.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk140_component1_neg : compactSamplesD6Chunk140.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk140_component1 : compactSamplesD6Chunk140.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk140_component1_pos compactSamplesD6Chunk140_component1_neg

theorem compactSamplesD6Chunk140_component2_pos : compactSamplesD6Chunk140.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk140_component2_neg : compactSamplesD6Chunk140.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk140_component2 : compactSamplesD6Chunk140.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk140_component2_pos compactSamplesD6Chunk140_component2_neg

theorem compactSamplesD6Chunk140_component3_pos : compactSamplesD6Chunk140.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk140_component3_neg : compactSamplesD6Chunk140.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk140_component3 : compactSamplesD6Chunk140.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk140_component3_pos compactSamplesD6Chunk140_component3_neg

theorem compactSamplesD6Chunk140_checked : compactSamplesD6Chunk140.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk140_component0 compactSamplesD6Chunk140_component1 compactSamplesD6Chunk140_component2 compactSamplesD6Chunk140_component3

end Goldbach.DS6.Finite
