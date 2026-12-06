import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk213 : List (CompactSampleData 6) := [
  ⟨⟨![6232, 6785, 7450, 7954, 8827, 9552], 13⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![4435, 4583, 5168, 5427, 6375, 6412], 9⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk213_component0_pos : compactSamplesD6Chunk213.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk213_component0_neg : compactSamplesD6Chunk213.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk213_component0 : compactSamplesD6Chunk213.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk213_component0_pos compactSamplesD6Chunk213_component0_neg

theorem compactSamplesD6Chunk213_component1_pos : compactSamplesD6Chunk213.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk213_component1_neg : compactSamplesD6Chunk213.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk213_component1 : compactSamplesD6Chunk213.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk213_component1_pos compactSamplesD6Chunk213_component1_neg

theorem compactSamplesD6Chunk213_component2_pos : compactSamplesD6Chunk213.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk213_component2_neg : compactSamplesD6Chunk213.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk213_component2 : compactSamplesD6Chunk213.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk213_component2_pos compactSamplesD6Chunk213_component2_neg

theorem compactSamplesD6Chunk213_component3_pos : compactSamplesD6Chunk213.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk213_component3_neg : compactSamplesD6Chunk213.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk213_component3 : compactSamplesD6Chunk213.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk213_component3_pos compactSamplesD6Chunk213_component3_neg

theorem compactSamplesD6Chunk213_checked : compactSamplesD6Chunk213.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk213_component0 compactSamplesD6Chunk213_component1 compactSamplesD6Chunk213_component2 compactSamplesD6Chunk213_component3

def compactSamplesD6Chunk214 : List (CompactSampleData 6) := [
  ⟨⟨![8705, 9323, 10416, 10895, 11660, 13801], 18⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![5906, 6267, 6854, 7088, 7500, 9585], 12⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

theorem compactSamplesD6Chunk214_component0_pos : compactSamplesD6Chunk214.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk214_component0_neg : compactSamplesD6Chunk214.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk214_component0 : compactSamplesD6Chunk214.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk214_component0_pos compactSamplesD6Chunk214_component0_neg

theorem compactSamplesD6Chunk214_component1_pos : compactSamplesD6Chunk214.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk214_component1_neg : compactSamplesD6Chunk214.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk214_component1 : compactSamplesD6Chunk214.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk214_component1_pos compactSamplesD6Chunk214_component1_neg

theorem compactSamplesD6Chunk214_component2_pos : compactSamplesD6Chunk214.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk214_component2_neg : compactSamplesD6Chunk214.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk214_component2 : compactSamplesD6Chunk214.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk214_component2_pos compactSamplesD6Chunk214_component2_neg

theorem compactSamplesD6Chunk214_component3_pos : compactSamplesD6Chunk214.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk214_component3_neg : compactSamplesD6Chunk214.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk214_component3 : compactSamplesD6Chunk214.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk214_component3_pos compactSamplesD6Chunk214_component3_neg

theorem compactSamplesD6Chunk214_checked : compactSamplesD6Chunk214.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk214_component0 compactSamplesD6Chunk214_component1 compactSamplesD6Chunk214_component2 compactSamplesD6Chunk214_component3

end Goldbach.DS6.Finite
