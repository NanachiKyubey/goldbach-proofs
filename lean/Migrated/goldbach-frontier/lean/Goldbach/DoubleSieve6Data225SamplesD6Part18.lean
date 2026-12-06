import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk035 : List (CompactSampleData 6) := [
  ⟨⟨![2826, 2854, 3214, 3270, 3382, 6054], 6⟩, ⟨⟨11870000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11777777854⟩⟩⟩,
  ⟨⟨![8588, 8706, 8942, 9936, 10104, 18524], 18⟩, ⟨⟨11900000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11751111184⟩⟩⟩]

theorem compactSamplesD6Chunk035_component0_pos : compactSamplesD6Chunk035.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk035_component0_neg : compactSamplesD6Chunk035.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk035_component0 : compactSamplesD6Chunk035.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk035_component0_pos compactSamplesD6Chunk035_component0_neg

theorem compactSamplesD6Chunk035_component1_pos : compactSamplesD6Chunk035.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk035_component1_neg : compactSamplesD6Chunk035.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk035_component1 : compactSamplesD6Chunk035.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk035_component1_pos compactSamplesD6Chunk035_component1_neg

theorem compactSamplesD6Chunk035_component2_pos : compactSamplesD6Chunk035.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk035_component2_neg : compactSamplesD6Chunk035.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk035_component2 : compactSamplesD6Chunk035.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk035_component2_pos compactSamplesD6Chunk035_component2_neg

theorem compactSamplesD6Chunk035_component3_pos : compactSamplesD6Chunk035.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk035_component3_neg : compactSamplesD6Chunk035.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk035_component3 : compactSamplesD6Chunk035.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk035_component3_pos compactSamplesD6Chunk035_component3_neg

theorem compactSamplesD6Chunk035_checked : compactSamplesD6Chunk035.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk035_component0 compactSamplesD6Chunk035_component1 compactSamplesD6Chunk035_component2 compactSamplesD6Chunk035_component3

def compactSamplesD6Chunk036 : List (CompactSampleData 6) := [
  ⟨⟨![8013, 8226, 8726, 8888, 9204, 18143], 17⟩, ⟨⟨11960000000, 11960000000⟩, ⟨12493333328, 12511111072⟩, ⟨12000000000, 11970000000⟩, ⟨12002222222, 11724444514⟩⟩⟩,
  ⟨⟨![9059, 9272, 9610, 9772, 10292, 20395], 19⟩, ⟨⟨11960000000, 11960000000⟩, ⟨12493333328, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11713333402⟩⟩⟩]

theorem compactSamplesD6Chunk036_component0_pos : compactSamplesD6Chunk036.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk036_component0_neg : compactSamplesD6Chunk036.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk036_component0 : compactSamplesD6Chunk036.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk036_component0_pos compactSamplesD6Chunk036_component0_neg

theorem compactSamplesD6Chunk036_component1_pos : compactSamplesD6Chunk036.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk036_component1_neg : compactSamplesD6Chunk036.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk036_component1 : compactSamplesD6Chunk036.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk036_component1_pos compactSamplesD6Chunk036_component1_neg

theorem compactSamplesD6Chunk036_component2_pos : compactSamplesD6Chunk036.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk036_component2_neg : compactSamplesD6Chunk036.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk036_component2 : compactSamplesD6Chunk036.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk036_component2_pos compactSamplesD6Chunk036_component2_neg

theorem compactSamplesD6Chunk036_component3_pos : compactSamplesD6Chunk036.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk036_component3_neg : compactSamplesD6Chunk036.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk036_component3 : compactSamplesD6Chunk036.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk036_component3_pos compactSamplesD6Chunk036_component3_neg

theorem compactSamplesD6Chunk036_checked : compactSamplesD6Chunk036.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk036_component0 compactSamplesD6Chunk036_component1 compactSamplesD6Chunk036_component2 compactSamplesD6Chunk036_component3

end Goldbach.DS6.Finite
