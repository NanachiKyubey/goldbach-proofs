import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk209 : List (CompactSampleData 6) := [
  ⟨⟨![6886, 7094, 8160, 8264, 9258, 10738], 14⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![5958, 6166, 6880, 6984, 7513, 9699], 12⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

theorem compactSamplesD6Chunk209_component0_pos : compactSamplesD6Chunk209.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk209_component0_neg : compactSamplesD6Chunk209.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk209_component0 : compactSamplesD6Chunk209.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk209_component0_pos compactSamplesD6Chunk209_component0_neg

theorem compactSamplesD6Chunk209_component1_pos : compactSamplesD6Chunk209.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk209_component1_neg : compactSamplesD6Chunk209.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk209_component1 : compactSamplesD6Chunk209.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk209_component1_pos compactSamplesD6Chunk209_component1_neg

theorem compactSamplesD6Chunk209_component2_pos : compactSamplesD6Chunk209.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk209_component2_neg : compactSamplesD6Chunk209.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk209_component2 : compactSamplesD6Chunk209.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk209_component2_pos compactSamplesD6Chunk209_component2_neg

theorem compactSamplesD6Chunk209_component3_pos : compactSamplesD6Chunk209.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk209_component3_neg : compactSamplesD6Chunk209.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk209_component3 : compactSamplesD6Chunk209.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk209_component3_pos compactSamplesD6Chunk209_component3_neg

theorem compactSamplesD6Chunk209_checked : compactSamplesD6Chunk209.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk209_component0 compactSamplesD6Chunk209_component1 compactSamplesD6Chunk209_component2 compactSamplesD6Chunk209_component3

def compactSamplesD6Chunk210 : List (CompactSampleData 6) := [
  ⟨⟨![3786, 4119, 4602, 4787, 5716, 5790], 8⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![6613, 7194, 8016, 8640, 9569, 10368], 14⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

theorem compactSamplesD6Chunk210_component0_pos : compactSamplesD6Chunk210.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk210_component0_neg : compactSamplesD6Chunk210.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk210_component0 : compactSamplesD6Chunk210.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk210_component0_pos compactSamplesD6Chunk210_component0_neg

theorem compactSamplesD6Chunk210_component1_pos : compactSamplesD6Chunk210.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk210_component1_neg : compactSamplesD6Chunk210.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk210_component1 : compactSamplesD6Chunk210.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk210_component1_pos compactSamplesD6Chunk210_component1_neg

theorem compactSamplesD6Chunk210_component2_pos : compactSamplesD6Chunk210.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk210_component2_neg : compactSamplesD6Chunk210.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk210_component2 : compactSamplesD6Chunk210.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk210_component2_pos compactSamplesD6Chunk210_component2_neg

theorem compactSamplesD6Chunk210_component3_pos : compactSamplesD6Chunk210.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk210_component3_neg : compactSamplesD6Chunk210.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk210_component3 : compactSamplesD6Chunk210.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk210_component3_pos compactSamplesD6Chunk210_component3_neg

theorem compactSamplesD6Chunk210_checked : compactSamplesD6Chunk210.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk210_component0 compactSamplesD6Chunk210_component1 compactSamplesD6Chunk210_component2 compactSamplesD6Chunk210_component3

end Goldbach.DS6.Finite
