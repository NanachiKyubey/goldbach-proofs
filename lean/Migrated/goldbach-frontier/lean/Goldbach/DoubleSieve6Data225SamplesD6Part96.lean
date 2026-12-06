import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk191 : List (CompactSampleData 6) := [
  ⟨⟨![6145, 6208, 7540, 7925, 8101, 10881], 13⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4729920646⟩⟩⟩,
  ⟨⟨![7147, 7284, 8598, 8909, 9196, 12866], 15⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4740587312⟩⟩⟩]

theorem compactSamplesD6Chunk191_component0_pos : compactSamplesD6Chunk191.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk191_component0_neg : compactSamplesD6Chunk191.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk191_component0 : compactSamplesD6Chunk191.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk191_component0_pos compactSamplesD6Chunk191_component0_neg

theorem compactSamplesD6Chunk191_component1_pos : compactSamplesD6Chunk191.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk191_component1_neg : compactSamplesD6Chunk191.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk191_component1 : compactSamplesD6Chunk191.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk191_component1_pos compactSamplesD6Chunk191_component1_neg

theorem compactSamplesD6Chunk191_component2_pos : compactSamplesD6Chunk191.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk191_component2_neg : compactSamplesD6Chunk191.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk191_component2 : compactSamplesD6Chunk191.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk191_component2_pos compactSamplesD6Chunk191_component2_neg

theorem compactSamplesD6Chunk191_component3_pos : compactSamplesD6Chunk191.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk191_component3_neg : compactSamplesD6Chunk191.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk191_component3 : compactSamplesD6Chunk191.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk191_component3_pos compactSamplesD6Chunk191_component3_neg

theorem compactSamplesD6Chunk191_checked : compactSamplesD6Chunk191.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk191_component0 compactSamplesD6Chunk191_component1 compactSamplesD6Chunk191_component2 compactSamplesD6Chunk191_component3

def compactSamplesD6Chunk192 : List (CompactSampleData 6) := [
  ⟨⟨![6198, 6261, 7540, 7978, 8048, 10775], 13⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![7237, 7374, 8598, 8999, 9106, 12686], 15⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4760000000⟩, ⟨4803333334, 4735626996⟩⟩⟩]

theorem compactSamplesD6Chunk192_component0_pos : compactSamplesD6Chunk192.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk192_component0_neg : compactSamplesD6Chunk192.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk192_component0 : compactSamplesD6Chunk192.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk192_component0_pos compactSamplesD6Chunk192_component0_neg

theorem compactSamplesD6Chunk192_component1_pos : compactSamplesD6Chunk192.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk192_component1_neg : compactSamplesD6Chunk192.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk192_component1 : compactSamplesD6Chunk192.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk192_component1_pos compactSamplesD6Chunk192_component1_neg

theorem compactSamplesD6Chunk192_component2_pos : compactSamplesD6Chunk192.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk192_component2_neg : compactSamplesD6Chunk192.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk192_component2 : compactSamplesD6Chunk192.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk192_component2_pos compactSamplesD6Chunk192_component2_neg

theorem compactSamplesD6Chunk192_component3_pos : compactSamplesD6Chunk192.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk192_component3_neg : compactSamplesD6Chunk192.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk192_component3 : compactSamplesD6Chunk192.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk192_component3_pos compactSamplesD6Chunk192_component3_neg

theorem compactSamplesD6Chunk192_checked : compactSamplesD6Chunk192.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk192_component0 compactSamplesD6Chunk192_component1 compactSamplesD6Chunk192_component2 compactSamplesD6Chunk192_component3

end Goldbach.DS6.Finite
