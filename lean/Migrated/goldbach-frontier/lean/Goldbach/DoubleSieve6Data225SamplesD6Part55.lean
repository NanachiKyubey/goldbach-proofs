import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk109 : List (CompactSampleData 6) := [
  ⟨⟨![11160, 11243, 11409, 12534, 13258, 23196], 23⟩, ⟨⟨9550000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9603333334, 9421547676⟩⟩⟩,
  ⟨⟨![11553, 11794, 12191, 12952, 14027, 23883], 24⟩, ⟨⟨9550000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9530000000⟩, ⟨9603333334, 9442738156⟩⟩⟩]

theorem compactSamplesD6Chunk109_component0_pos : compactSamplesD6Chunk109.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk109_component0_neg : compactSamplesD6Chunk109.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk109_component0 : compactSamplesD6Chunk109.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk109_component0_pos compactSamplesD6Chunk109_component0_neg

theorem compactSamplesD6Chunk109_component1_pos : compactSamplesD6Chunk109.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk109_component1_neg : compactSamplesD6Chunk109.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk109_component1 : compactSamplesD6Chunk109.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk109_component1_pos compactSamplesD6Chunk109_component1_neg

theorem compactSamplesD6Chunk109_component2_pos : compactSamplesD6Chunk109.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk109_component2_neg : compactSamplesD6Chunk109.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk109_component2 : compactSamplesD6Chunk109.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk109_component2_pos compactSamplesD6Chunk109_component2_neg

theorem compactSamplesD6Chunk109_component3_pos : compactSamplesD6Chunk109.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk109_component3_neg : compactSamplesD6Chunk109.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk109_component3 : compactSamplesD6Chunk109.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk109_component3_pos compactSamplesD6Chunk109_component3_neg

theorem compactSamplesD6Chunk109_checked : compactSamplesD6Chunk109.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk109_component0 compactSamplesD6Chunk109_component1 compactSamplesD6Chunk109_component2 compactSamplesD6Chunk109_component3

def compactSamplesD6Chunk110 : List (CompactSampleData 6) := [
  ⟨⟨![11165, 11378, 11503, 12440, 13639, 22675], 23⟩, ⟨⟨9550000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9510000000⟩, ⟨9603333334, 9453333396⟩⟩⟩,
  ⟨⟨![6644, 6718, 6866, 7654, 8072, 14446], 14⟩, ⟨⟨9580000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9603333334, 9417103230⟩⟩⟩]

theorem compactSamplesD6Chunk110_component0_pos : compactSamplesD6Chunk110.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk110_component0_neg : compactSamplesD6Chunk110.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk110_component0 : compactSamplesD6Chunk110.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk110_component0_pos compactSamplesD6Chunk110_component0_neg

theorem compactSamplesD6Chunk110_component1_pos : compactSamplesD6Chunk110.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk110_component1_neg : compactSamplesD6Chunk110.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk110_component1 : compactSamplesD6Chunk110.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk110_component1_pos compactSamplesD6Chunk110_component1_neg

theorem compactSamplesD6Chunk110_component2_pos : compactSamplesD6Chunk110.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk110_component2_neg : compactSamplesD6Chunk110.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk110_component2 : compactSamplesD6Chunk110.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk110_component2_pos compactSamplesD6Chunk110_component2_neg

theorem compactSamplesD6Chunk110_component3_pos : compactSamplesD6Chunk110.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk110_component3_neg : compactSamplesD6Chunk110.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk110_component3 : compactSamplesD6Chunk110.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk110_component3_pos compactSamplesD6Chunk110_component3_neg

theorem compactSamplesD6Chunk110_checked : compactSamplesD6Chunk110.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk110_component0 compactSamplesD6Chunk110_component1 compactSamplesD6Chunk110_component2 compactSamplesD6Chunk110_component3

end Goldbach.DS6.Finite
