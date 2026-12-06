import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk205 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 4082, 4602, 4713, 5753, 5827], 8⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![4324, 4509, 5168, 5390, 6412, 6597], 9⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

theorem compactSamplesD6Chunk205_component0_pos : compactSamplesD6Chunk205.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk205_component0_neg : compactSamplesD6Chunk205.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk205_component0 : compactSamplesD6Chunk205.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk205_component0_pos compactSamplesD6Chunk205_component0_neg

theorem compactSamplesD6Chunk205_component1_pos : compactSamplesD6Chunk205.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk205_component1_neg : compactSamplesD6Chunk205.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk205_component1 : compactSamplesD6Chunk205.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk205_component1_pos compactSamplesD6Chunk205_component1_neg

theorem compactSamplesD6Chunk205_component2_pos : compactSamplesD6Chunk205.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk205_component2_neg : compactSamplesD6Chunk205.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk205_component2 : compactSamplesD6Chunk205.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk205_component2_pos compactSamplesD6Chunk205_component2_neg

theorem compactSamplesD6Chunk205_component3_pos : compactSamplesD6Chunk205.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk205_component3_neg : compactSamplesD6Chunk205.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk205_component3 : compactSamplesD6Chunk205.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk205_component3_pos compactSamplesD6Chunk205_component3_neg

theorem compactSamplesD6Chunk205_checked : compactSamplesD6Chunk205.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk205_component0 compactSamplesD6Chunk205_component1 compactSamplesD6Chunk205_component2 compactSamplesD6Chunk205_component3

def compactSamplesD6Chunk206 : List (CompactSampleData 6) := [
  ⟨⟨![5326, 5437, 6300, 6670, 7878, 7989], 11⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![8623, 8877, 10390, 10851, 11761, 14298], 18⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

theorem compactSamplesD6Chunk206_component0_pos : compactSamplesD6Chunk206.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk206_component0_neg : compactSamplesD6Chunk206.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk206_component0 : compactSamplesD6Chunk206.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk206_component0_pos compactSamplesD6Chunk206_component0_neg

theorem compactSamplesD6Chunk206_component1_pos : compactSamplesD6Chunk206.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk206_component1_neg : compactSamplesD6Chunk206.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk206_component1 : compactSamplesD6Chunk206.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk206_component1_pos compactSamplesD6Chunk206_component1_neg

theorem compactSamplesD6Chunk206_component2_pos : compactSamplesD6Chunk206.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk206_component2_neg : compactSamplesD6Chunk206.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk206_component2 : compactSamplesD6Chunk206.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk206_component2_pos compactSamplesD6Chunk206_component2_neg

theorem compactSamplesD6Chunk206_component3_pos : compactSamplesD6Chunk206.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk206_component3_neg : compactSamplesD6Chunk206.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk206_component3 : compactSamplesD6Chunk206.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk206_component3_pos compactSamplesD6Chunk206_component3_neg

theorem compactSamplesD6Chunk206_checked : compactSamplesD6Chunk206.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk206_component0 compactSamplesD6Chunk206_component1 compactSamplesD6Chunk206_component2 compactSamplesD6Chunk206_component3

end Goldbach.DS6.Finite
