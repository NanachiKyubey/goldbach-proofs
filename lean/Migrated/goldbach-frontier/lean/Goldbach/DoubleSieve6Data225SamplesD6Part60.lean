import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk119 : List (CompactSampleData 6) := [
  ⟨⟨![8801, 9014, 9176, 9798, 11189, 16822], 18⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9602960318, 9453333396⟩⟩⟩,
  ⟨⟨![8588, 8801, 8963, 9724, 11652, 17072], 18⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9453333396⟩⟩⟩]

theorem compactSamplesD6Chunk119_component0_pos : compactSamplesD6Chunk119.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk119_component0_neg : compactSamplesD6Chunk119.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk119_component0 : compactSamplesD6Chunk119.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk119_component0_pos compactSamplesD6Chunk119_component0_neg

theorem compactSamplesD6Chunk119_component1_pos : compactSamplesD6Chunk119.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk119_component1_neg : compactSamplesD6Chunk119.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk119_component1 : compactSamplesD6Chunk119.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk119_component1_pos compactSamplesD6Chunk119_component1_neg

theorem compactSamplesD6Chunk119_component2_pos : compactSamplesD6Chunk119.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk119_component2_neg : compactSamplesD6Chunk119.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk119_component2 : compactSamplesD6Chunk119.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk119_component2_pos compactSamplesD6Chunk119_component2_neg

theorem compactSamplesD6Chunk119_component3_pos : compactSamplesD6Chunk119.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk119_component3_neg : compactSamplesD6Chunk119.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk119_component3 : compactSamplesD6Chunk119.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk119_component3_pos compactSamplesD6Chunk119_component3_neg

theorem compactSamplesD6Chunk119_checked : compactSamplesD6Chunk119.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk119_component0 compactSamplesD6Chunk119_component1 compactSamplesD6Chunk119_component2 compactSamplesD6Chunk119_component3

def compactSamplesD6Chunk120 : List (CompactSampleData 6) := [
  ⟨⟨![4213, 4287, 4324, 4398, 5168, 10010], 9⟩, ⟨⟨9660000000, 9660000000⟩, ⟨10066666662, 10035555522⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9380873060⟩⟩⟩,
  ⟨⟨![9181, 9301, 9361, 10308, 10391, 16258], 18⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7080000000⟩, ⟨7200000000, 7106666698⟩⟩⟩]

theorem compactSamplesD6Chunk120_component0_pos : compactSamplesD6Chunk120.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk120_component0_neg : compactSamplesD6Chunk120.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk120_component0 : compactSamplesD6Chunk120.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk120_component0_pos compactSamplesD6Chunk120_component0_neg

theorem compactSamplesD6Chunk120_component1_pos : compactSamplesD6Chunk120.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk120_component1_neg : compactSamplesD6Chunk120.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk120_component1 : compactSamplesD6Chunk120.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk120_component1_pos compactSamplesD6Chunk120_component1_neg

theorem compactSamplesD6Chunk120_component2_pos : compactSamplesD6Chunk120.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk120_component2_neg : compactSamplesD6Chunk120.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk120_component2 : compactSamplesD6Chunk120.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk120_component2_pos compactSamplesD6Chunk120_component2_neg

theorem compactSamplesD6Chunk120_component3_pos : compactSamplesD6Chunk120.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk120_component3_neg : compactSamplesD6Chunk120.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk120_component3 : compactSamplesD6Chunk120.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk120_component3_pos compactSamplesD6Chunk120_component3_neg

theorem compactSamplesD6Chunk120_checked : compactSamplesD6Chunk120.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk120_component0 compactSamplesD6Chunk120_component1 compactSamplesD6Chunk120_component2 compactSamplesD6Chunk120_component3

end Goldbach.DS6.Finite
