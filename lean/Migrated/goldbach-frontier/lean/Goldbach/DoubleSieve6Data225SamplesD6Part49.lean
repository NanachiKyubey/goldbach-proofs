import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk097 : List (CompactSampleData 6) := [
  ⟨⟨![6764, 6810, 6833, 6879, 7404, 12110], 13⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9360000000⟩, ⟨9602960318, 9435555620⟩⟩⟩,
  ⟨⟨![6556, 7089, 7209, 7269, 8044, 14233], 14⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9603333334, 9421547676⟩⟩⟩]

theorem compactSamplesD6Chunk097_component0_pos : compactSamplesD6Chunk097.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk097_component0_neg : compactSamplesD6Chunk097.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk097_component0 : compactSamplesD6Chunk097.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk097_component0_pos compactSamplesD6Chunk097_component0_neg

theorem compactSamplesD6Chunk097_component1_pos : compactSamplesD6Chunk097.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk097_component1_neg : compactSamplesD6Chunk097.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk097_component1 : compactSamplesD6Chunk097.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk097_component1_pos compactSamplesD6Chunk097_component1_neg

theorem compactSamplesD6Chunk097_component2_pos : compactSamplesD6Chunk097.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk097_component2_neg : compactSamplesD6Chunk097.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk097_component2 : compactSamplesD6Chunk097.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk097_component2_pos compactSamplesD6Chunk097_component2_neg

theorem compactSamplesD6Chunk097_component3_pos : compactSamplesD6Chunk097.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk097_component3_neg : compactSamplesD6Chunk097.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk097_component3 : compactSamplesD6Chunk097.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk097_component3_pos compactSamplesD6Chunk097_component3_neg

theorem compactSamplesD6Chunk097_checked : compactSamplesD6Chunk097.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk097_component0 compactSamplesD6Chunk097_component1 compactSamplesD6Chunk097_component2 compactSamplesD6Chunk097_component3

def compactSamplesD6Chunk098 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3897, 3971, 4082, 4602, 8425], 8⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9560000000⟩, ⟨9603333334, 9410952436⟩⟩⟩,
  ⟨⟨![8681, 9010, 9148, 9477, 10326, 18158], 18⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9520000000⟩, ⟨9603333334, 9432142916⟩⟩⟩]

theorem compactSamplesD6Chunk098_component0_pos : compactSamplesD6Chunk098.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk098_component0_neg : compactSamplesD6Chunk098.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk098_component0 : compactSamplesD6Chunk098.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk098_component0_pos compactSamplesD6Chunk098_component0_neg

theorem compactSamplesD6Chunk098_component1_pos : compactSamplesD6Chunk098.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk098_component1_neg : compactSamplesD6Chunk098.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk098_component1 : compactSamplesD6Chunk098.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk098_component1_pos compactSamplesD6Chunk098_component1_neg

theorem compactSamplesD6Chunk098_component2_pos : compactSamplesD6Chunk098.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk098_component2_neg : compactSamplesD6Chunk098.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk098_component2 : compactSamplesD6Chunk098.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk098_component2_pos compactSamplesD6Chunk098_component2_neg

theorem compactSamplesD6Chunk098_component3_pos : compactSamplesD6Chunk098.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk098_component3_neg : compactSamplesD6Chunk098.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk098_component3 : compactSamplesD6Chunk098.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk098_component3_pos compactSamplesD6Chunk098_component3_neg

theorem compactSamplesD6Chunk098_checked : compactSamplesD6Chunk098.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk098_component0 compactSamplesD6Chunk098_component1 compactSamplesD6Chunk098_component2 compactSamplesD6Chunk098_component3

end Goldbach.DS6.Finite
