import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk197 : List (CompactSampleData 6) := [
  ⟨⟨![2790, 3186, 3414, 3807, 3825, 4578], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![7506, 8173, 9210, 9893, 10063, 12755], 16⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

theorem compactSamplesD6Chunk197_component0_pos : compactSamplesD6Chunk197.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk197_component0_neg : compactSamplesD6Chunk197.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk197_component0 : compactSamplesD6Chunk197.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk197_component0_pos compactSamplesD6Chunk197_component0_neg

theorem compactSamplesD6Chunk197_component1_pos : compactSamplesD6Chunk197.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk197_component1_neg : compactSamplesD6Chunk197.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk197_component1 : compactSamplesD6Chunk197.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk197_component1_pos compactSamplesD6Chunk197_component1_neg

theorem compactSamplesD6Chunk197_component2_pos : compactSamplesD6Chunk197.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk197_component2_neg : compactSamplesD6Chunk197.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk197_component2 : compactSamplesD6Chunk197.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk197_component2_pos compactSamplesD6Chunk197_component2_neg

theorem compactSamplesD6Chunk197_component3_pos : compactSamplesD6Chunk197.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk197_component3_neg : compactSamplesD6Chunk197.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk197_component3 : compactSamplesD6Chunk197.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk197_component3_pos compactSamplesD6Chunk197_component3_neg

theorem compactSamplesD6Chunk197_checked : compactSamplesD6Chunk197.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk197_component0 compactSamplesD6Chunk197_component1 compactSamplesD6Chunk197_component2 compactSamplesD6Chunk197_component3

def compactSamplesD6Chunk198 : List (CompactSampleData 6) := [
  ⟨⟨![5681, 6174, 6854, 7181, 7407, 9903], 12⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4735626996⟩⟩⟩,
  ⟨⟨![2799, 3204, 3414, 3798, 3816, 4569], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk198_component0_pos : compactSamplesD6Chunk198.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk198_component0_neg : compactSamplesD6Chunk198.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk198_component0 : compactSamplesD6Chunk198.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk198_component0_pos compactSamplesD6Chunk198_component0_neg

theorem compactSamplesD6Chunk198_component1_pos : compactSamplesD6Chunk198.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk198_component1_neg : compactSamplesD6Chunk198.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk198_component1 : compactSamplesD6Chunk198.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk198_component1_pos compactSamplesD6Chunk198_component1_neg

theorem compactSamplesD6Chunk198_component2_pos : compactSamplesD6Chunk198.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk198_component2_neg : compactSamplesD6Chunk198.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk198_component2 : compactSamplesD6Chunk198.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk198_component2_pos compactSamplesD6Chunk198_component2_neg

theorem compactSamplesD6Chunk198_component3_pos : compactSamplesD6Chunk198.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk198_component3_neg : compactSamplesD6Chunk198.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk198_component3 : compactSamplesD6Chunk198.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk198_component3_pos compactSamplesD6Chunk198_component3_neg

theorem compactSamplesD6Chunk198_checked : compactSamplesD6Chunk198.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk198_component0 compactSamplesD6Chunk198_component1 compactSamplesD6Chunk198_component2 compactSamplesD6Chunk198_component3

end Goldbach.DS6.Finite
