import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk101 : List (CompactSampleData 6) := [
  ⟨⟨![8838, 9042, 9144, 9348, 10402, 18026], 18⟩, ⟨⟨9580000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9480000000⟩, ⟨9603333334, 9453333396⟩⟩⟩,
  ⟨⟨![3786, 3860, 3934, 4119, 4602, 8499], 8⟩, ⟨⟨9610000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9560000000⟩, ⟨9603333334, 9406507990⟩⟩⟩]

theorem compactSamplesD6Chunk101_component0_pos : compactSamplesD6Chunk101.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk101_component0_neg : compactSamplesD6Chunk101.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk101_component0 : compactSamplesD6Chunk101.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk101_component0_pos compactSamplesD6Chunk101_component0_neg

theorem compactSamplesD6Chunk101_component1_pos : compactSamplesD6Chunk101.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk101_component1_neg : compactSamplesD6Chunk101.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk101_component1 : compactSamplesD6Chunk101.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk101_component1_pos compactSamplesD6Chunk101_component1_neg

theorem compactSamplesD6Chunk101_component2_pos : compactSamplesD6Chunk101.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk101_component2_neg : compactSamplesD6Chunk101.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk101_component2 : compactSamplesD6Chunk101.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk101_component2_pos compactSamplesD6Chunk101_component2_neg

theorem compactSamplesD6Chunk101_component3_pos : compactSamplesD6Chunk101.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk101_component3_neg : compactSamplesD6Chunk101.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk101_component3 : compactSamplesD6Chunk101.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk101_component3_pos compactSamplesD6Chunk101_component3_neg

theorem compactSamplesD6Chunk101_checked : compactSamplesD6Chunk101.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk101_component0 compactSamplesD6Chunk101_component1 compactSamplesD6Chunk101_component2 compactSamplesD6Chunk101_component3

def compactSamplesD6Chunk102 : List (CompactSampleData 6) := [
  ⟨⟨![4788, 4825, 4899, 5232, 5734, 10522], 10⟩, ⟨⟨9610000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9603333334, 9417103230⟩⟩⟩,
  ⟨⟨![4287, 4324, 4435, 4583, 5168, 9603], 9⟩, ⟨⟨9610000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9580000000⟩, ⟨9603333334, 9395912750⟩⟩⟩]

theorem compactSamplesD6Chunk102_component0_pos : compactSamplesD6Chunk102.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk102_component0_neg : compactSamplesD6Chunk102.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk102_component0 : compactSamplesD6Chunk102.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk102_component0_pos compactSamplesD6Chunk102_component0_neg

theorem compactSamplesD6Chunk102_component1_pos : compactSamplesD6Chunk102.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk102_component1_neg : compactSamplesD6Chunk102.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk102_component1 : compactSamplesD6Chunk102.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk102_component1_pos compactSamplesD6Chunk102_component1_neg

theorem compactSamplesD6Chunk102_component2_pos : compactSamplesD6Chunk102.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk102_component2_neg : compactSamplesD6Chunk102.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk102_component2 : compactSamplesD6Chunk102.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk102_component2_pos compactSamplesD6Chunk102_component2_neg

theorem compactSamplesD6Chunk102_component3_pos : compactSamplesD6Chunk102.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk102_component3_neg : compactSamplesD6Chunk102.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk102_component3 : compactSamplesD6Chunk102.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk102_component3_pos compactSamplesD6Chunk102_component3_neg

theorem compactSamplesD6Chunk102_checked : compactSamplesD6Chunk102.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk102_component0 compactSamplesD6Chunk102_component1 compactSamplesD6Chunk102_component2 compactSamplesD6Chunk102_component3

end Goldbach.DS6.Finite
