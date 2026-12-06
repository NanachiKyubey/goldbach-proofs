import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk107 : List (CompactSampleData 6) := [
  ⟨⟨![18773, 19014, 19417, 20632, 22156, 36808], 38⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9510000000⟩, ⟨9602960318, 9453333396⟩⟩⟩,
  ⟨⟨![10513, 10651, 11054, 11430, 12061, 19891], 21⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9450000000⟩, ⟨9602960318, 9444444508⟩⟩⟩]

theorem compactSamplesD6Chunk107_component0_pos : compactSamplesD6Chunk107.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk107_component0_neg : compactSamplesD6Chunk107.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk107_component0 : compactSamplesD6Chunk107.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk107_component0_pos compactSamplesD6Chunk107_component0_neg

theorem compactSamplesD6Chunk107_component1_pos : compactSamplesD6Chunk107.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk107_component1_neg : compactSamplesD6Chunk107.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk107_component1 : compactSamplesD6Chunk107.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk107_component1_pos compactSamplesD6Chunk107_component1_neg

theorem compactSamplesD6Chunk107_component2_pos : compactSamplesD6Chunk107.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk107_component2_neg : compactSamplesD6Chunk107.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk107_component2 : compactSamplesD6Chunk107.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk107_component2_pos compactSamplesD6Chunk107_component2_neg

theorem compactSamplesD6Chunk107_component3_pos : compactSamplesD6Chunk107.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk107_component3_neg : compactSamplesD6Chunk107.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk107_component3 : compactSamplesD6Chunk107.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk107_component3_pos compactSamplesD6Chunk107_component3_neg

theorem compactSamplesD6Chunk107_checked : compactSamplesD6Chunk107.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk107_component0 compactSamplesD6Chunk107_component1 compactSamplesD6Chunk107_component2 compactSamplesD6Chunk107_component3

def compactSamplesD6Chunk108 : List (CompactSampleData 6) := [
  ⟨⟨![8165, 8285, 8345, 8758, 9139, 14908], 16⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9420000000⟩, ⟨9602960318, 9440000064⟩⟩⟩,
  ⟨⟨![10514, 10889, 11101, 11894, 12775, 22027], 22⟩, ⟨⟨9550000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9550000000⟩, ⟨9603333334, 9432142916⟩⟩⟩]

theorem compactSamplesD6Chunk108_component0_pos : compactSamplesD6Chunk108.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk108_component0_neg : compactSamplesD6Chunk108.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk108_component0 : compactSamplesD6Chunk108.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk108_component0_pos compactSamplesD6Chunk108_component0_neg

theorem compactSamplesD6Chunk108_component1_pos : compactSamplesD6Chunk108.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk108_component1_neg : compactSamplesD6Chunk108.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk108_component1 : compactSamplesD6Chunk108.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk108_component1_pos compactSamplesD6Chunk108_component1_neg

theorem compactSamplesD6Chunk108_component2_pos : compactSamplesD6Chunk108.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk108_component2_neg : compactSamplesD6Chunk108.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk108_component2 : compactSamplesD6Chunk108.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk108_component2_pos compactSamplesD6Chunk108_component2_neg

theorem compactSamplesD6Chunk108_component3_pos : compactSamplesD6Chunk108.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk108_component3_neg : compactSamplesD6Chunk108.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk108_component3 : compactSamplesD6Chunk108.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk108_component3_pos compactSamplesD6Chunk108_component3_neg

theorem compactSamplesD6Chunk108_checked : compactSamplesD6Chunk108.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk108_component0 compactSamplesD6Chunk108_component1 compactSamplesD6Chunk108_component2 compactSamplesD6Chunk108_component3

end Goldbach.DS6.Finite
