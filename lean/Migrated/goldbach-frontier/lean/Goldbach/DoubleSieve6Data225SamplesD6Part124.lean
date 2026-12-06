import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk247 : List (CompactSampleData 6) := [
  ⟨⟨![3996, 4047, 4098, 4268, 4370, 4421], 7⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩,
  ⟨⟨![3430, 3464, 3549, 3600, 3702, 3855], 6⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩]

theorem compactSamplesD6Chunk247_component0_pos : compactSamplesD6Chunk247.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk247_component0_neg : compactSamplesD6Chunk247.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk247_component0 : compactSamplesD6Chunk247.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk247_component0_pos compactSamplesD6Chunk247_component0_neg

theorem compactSamplesD6Chunk247_component1_pos : compactSamplesD6Chunk247.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk247_component1_neg : compactSamplesD6Chunk247.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk247_component1 : compactSamplesD6Chunk247.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk247_component1_pos compactSamplesD6Chunk247_component1_neg

theorem compactSamplesD6Chunk247_component2_pos : compactSamplesD6Chunk247.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk247_component2_neg : compactSamplesD6Chunk247.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk247_component2 : compactSamplesD6Chunk247.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk247_component2_pos compactSamplesD6Chunk247_component2_neg

theorem compactSamplesD6Chunk247_component3_pos : compactSamplesD6Chunk247.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk247_component3_neg : compactSamplesD6Chunk247.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk247_component3 : compactSamplesD6Chunk247.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk247_component3_pos compactSamplesD6Chunk247_component3_neg

theorem compactSamplesD6Chunk247_checked : compactSamplesD6Chunk247.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk247_component0 compactSamplesD6Chunk247_component1 compactSamplesD6Chunk247_component2 compactSamplesD6Chunk247_component3

def compactSamplesD6Chunk248 : List (CompactSampleData 6) := [
  ⟨⟨![3430, 3464, 3498, 3549, 3651, 4008], 6⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩]

theorem compactSamplesD6Chunk248_component0_pos : compactSamplesD6Chunk248.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk248_component0_neg : compactSamplesD6Chunk248.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk248_component0 : compactSamplesD6Chunk248.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk248_component0_pos compactSamplesD6Chunk248_component0_neg

theorem compactSamplesD6Chunk248_component1_pos : compactSamplesD6Chunk248.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk248_component1_neg : compactSamplesD6Chunk248.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk248_component1 : compactSamplesD6Chunk248.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk248_component1_pos compactSamplesD6Chunk248_component1_neg

theorem compactSamplesD6Chunk248_component2_pos : compactSamplesD6Chunk248.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk248_component2_neg : compactSamplesD6Chunk248.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk248_component2 : compactSamplesD6Chunk248.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk248_component2_pos compactSamplesD6Chunk248_component2_neg

theorem compactSamplesD6Chunk248_component3_pos : compactSamplesD6Chunk248.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk248_component3_neg : compactSamplesD6Chunk248.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk248_component3 : compactSamplesD6Chunk248.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk248_component3_pos compactSamplesD6Chunk248_component3_neg

theorem compactSamplesD6Chunk248_checked : compactSamplesD6Chunk248.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk248_component0 compactSamplesD6Chunk248_component1 compactSamplesD6Chunk248_component2 compactSamplesD6Chunk248_component3

end Goldbach.DS6.Finite
