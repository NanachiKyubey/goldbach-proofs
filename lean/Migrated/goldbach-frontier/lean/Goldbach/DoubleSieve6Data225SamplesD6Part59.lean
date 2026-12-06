import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk117 : List (CompactSampleData 6) := [
  ⟨⟨![9985, 10929, 11105, 11356, 12496, 19729], 21⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9602960318, 9448888952⟩⟩⟩,
  ⟨⟨![8683, 9109, 9271, 9726, 10976, 17035], 18⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9602960318, 9453333396⟩⟩⟩]

theorem compactSamplesD6Chunk117_component0_pos : compactSamplesD6Chunk117.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk117_component0_neg : compactSamplesD6Chunk117.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk117_component0 : compactSamplesD6Chunk117.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk117_component0_pos compactSamplesD6Chunk117_component0_neg

theorem compactSamplesD6Chunk117_component1_pos : compactSamplesD6Chunk117.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk117_component1_neg : compactSamplesD6Chunk117.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk117_component1 : compactSamplesD6Chunk117.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk117_component1_pos compactSamplesD6Chunk117_component1_neg

theorem compactSamplesD6Chunk117_component2_pos : compactSamplesD6Chunk117.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk117_component2_neg : compactSamplesD6Chunk117.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk117_component2 : compactSamplesD6Chunk117.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk117_component2_pos compactSamplesD6Chunk117_component2_neg

theorem compactSamplesD6Chunk117_component3_pos : compactSamplesD6Chunk117.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk117_component3_neg : compactSamplesD6Chunk117.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk117_component3 : compactSamplesD6Chunk117.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk117_component3_pos compactSamplesD6Chunk117_component3_neg

theorem compactSamplesD6Chunk117_checked : compactSamplesD6Chunk117.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk117_component0 compactSamplesD6Chunk117_component1 compactSamplesD6Chunk117_component2 compactSamplesD6Chunk117_component3

def compactSamplesD6Chunk118 : List (CompactSampleData 6) := [
  ⟨⟨![7542, 7968, 8130, 8622, 9909, 15429], 16⟩, ⟨⟨9490000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9603333334, 9453333396⟩⟩⟩,
  ⟨⟨![5215, 5289, 5326, 5400, 6300, 12070], 11⟩, ⟨⟨9700000000, 9700000000⟩, ⟨10086666668, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9371984172⟩⟩⟩]

theorem compactSamplesD6Chunk118_component0_pos : compactSamplesD6Chunk118.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk118_component0_neg : compactSamplesD6Chunk118.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk118_component0 : compactSamplesD6Chunk118.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk118_component0_pos compactSamplesD6Chunk118_component0_neg

theorem compactSamplesD6Chunk118_component1_pos : compactSamplesD6Chunk118.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk118_component1_neg : compactSamplesD6Chunk118.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk118_component1 : compactSamplesD6Chunk118.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk118_component1_pos compactSamplesD6Chunk118_component1_neg

theorem compactSamplesD6Chunk118_component2_pos : compactSamplesD6Chunk118.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk118_component2_neg : compactSamplesD6Chunk118.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk118_component2 : compactSamplesD6Chunk118.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk118_component2_pos compactSamplesD6Chunk118_component2_neg

theorem compactSamplesD6Chunk118_component3_pos : compactSamplesD6Chunk118.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk118_component3_neg : compactSamplesD6Chunk118.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk118_component3 : compactSamplesD6Chunk118.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk118_component3_pos compactSamplesD6Chunk118_component3_neg

theorem compactSamplesD6Chunk118_checked : compactSamplesD6Chunk118.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk118_component0 compactSamplesD6Chunk118_component1 compactSamplesD6Chunk118_component2 compactSamplesD6Chunk118_component3

end Goldbach.DS6.Finite
