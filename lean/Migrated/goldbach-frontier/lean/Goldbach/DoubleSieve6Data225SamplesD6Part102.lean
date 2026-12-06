import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk203 : List (CompactSampleData 6) := [
  ⟨⟨![2821, 2932, 3470, 3581, 4324, 4472], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4729920646⟩⟩⟩,
  ⟨⟨![2821, 2858, 3470, 3655, 4361, 4435], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4729920646⟩⟩⟩]

theorem compactSamplesD6Chunk203_component0_pos : compactSamplesD6Chunk203.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk203_component0_neg : compactSamplesD6Chunk203.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk203_component0 : compactSamplesD6Chunk203.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk203_component0_pos compactSamplesD6Chunk203_component0_neg

theorem compactSamplesD6Chunk203_component1_pos : compactSamplesD6Chunk203.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk203_component1_neg : compactSamplesD6Chunk203.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk203_component1 : compactSamplesD6Chunk203.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk203_component1_pos compactSamplesD6Chunk203_component1_neg

theorem compactSamplesD6Chunk203_component2_pos : compactSamplesD6Chunk203.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk203_component2_neg : compactSamplesD6Chunk203.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk203_component2 : compactSamplesD6Chunk203.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk203_component2_pos compactSamplesD6Chunk203_component2_neg

theorem compactSamplesD6Chunk203_component3_pos : compactSamplesD6Chunk203.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk203_component3_neg : compactSamplesD6Chunk203.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk203_component3 : compactSamplesD6Chunk203.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk203_component3_pos compactSamplesD6Chunk203_component3_neg

theorem compactSamplesD6Chunk203_checked : compactSamplesD6Chunk203.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk203_component0 compactSamplesD6Chunk203_component1 compactSamplesD6Chunk203_component2 compactSamplesD6Chunk203_component3

def compactSamplesD6Chunk204 : List (CompactSampleData 6) := [
  ⟨⟨![8496, 8750, 10390, 10724, 11925, 14515], 18⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4729920646⟩⟩⟩,
  ⟨⟨![6640, 6894, 7978, 8164, 8937, 11787], 14⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4740587312⟩⟩⟩]

theorem compactSamplesD6Chunk204_component0_pos : compactSamplesD6Chunk204.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk204_component0_neg : compactSamplesD6Chunk204.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk204_component0 : compactSamplesD6Chunk204.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk204_component0_pos compactSamplesD6Chunk204_component0_neg

theorem compactSamplesD6Chunk204_component1_pos : compactSamplesD6Chunk204.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk204_component1_neg : compactSamplesD6Chunk204.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk204_component1 : compactSamplesD6Chunk204.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk204_component1_pos compactSamplesD6Chunk204_component1_neg

theorem compactSamplesD6Chunk204_component2_pos : compactSamplesD6Chunk204.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk204_component2_neg : compactSamplesD6Chunk204.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk204_component2 : compactSamplesD6Chunk204.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk204_component2_pos compactSamplesD6Chunk204_component2_neg

theorem compactSamplesD6Chunk204_component3_pos : compactSamplesD6Chunk204.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk204_component3_neg : compactSamplesD6Chunk204.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk204_component3 : compactSamplesD6Chunk204.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk204_component3_pos compactSamplesD6Chunk204_component3_neg

theorem compactSamplesD6Chunk204_checked : compactSamplesD6Chunk204.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk204_component0 compactSamplesD6Chunk204_component1 compactSamplesD6Chunk204_component2 compactSamplesD6Chunk204_component3

end Goldbach.DS6.Finite
