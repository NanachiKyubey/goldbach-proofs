import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk217 : List (CompactSampleData 6) := [
  ⟨⟨![7846, 8784, 9152, 9310, 10078, 12430], 16⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![6149, 6545, 7524, 8380, 8641, 9561], 13⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

theorem compactSamplesD6Chunk217_component0_pos : compactSamplesD6Chunk217.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk217_component0_neg : compactSamplesD6Chunk217.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk217_component0 : compactSamplesD6Chunk217.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk217_component0_pos compactSamplesD6Chunk217_component0_neg

theorem compactSamplesD6Chunk217_component1_pos : compactSamplesD6Chunk217.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk217_component1_neg : compactSamplesD6Chunk217.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk217_component1 : compactSamplesD6Chunk217.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk217_component1_pos compactSamplesD6Chunk217_component1_neg

theorem compactSamplesD6Chunk217_component2_pos : compactSamplesD6Chunk217.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk217_component2_neg : compactSamplesD6Chunk217.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk217_component2 : compactSamplesD6Chunk217.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk217_component2_pos compactSamplesD6Chunk217_component2_neg

theorem compactSamplesD6Chunk217_component3_pos : compactSamplesD6Chunk217.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk217_component3_neg : compactSamplesD6Chunk217.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk217_component3 : compactSamplesD6Chunk217.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk217_component3_pos compactSamplesD6Chunk217_component3_neg

theorem compactSamplesD6Chunk217_checked : compactSamplesD6Chunk217.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk217_component0 compactSamplesD6Chunk217_component1 compactSamplesD6Chunk217_component2 compactSamplesD6Chunk217_component3

def compactSamplesD6Chunk218 : List (CompactSampleData 6) := [
  ⟨⟨![10504, 10874, 12822, 14470, 15047, 15483], 22⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![8155, 8357, 9876, 10776, 11009, 13027], 17⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

theorem compactSamplesD6Chunk218_component0_pos : compactSamplesD6Chunk218.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk218_component0_neg : compactSamplesD6Chunk218.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk218_component0 : compactSamplesD6Chunk218.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk218_component0_pos compactSamplesD6Chunk218_component0_neg

theorem compactSamplesD6Chunk218_component1_pos : compactSamplesD6Chunk218.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk218_component1_neg : compactSamplesD6Chunk218.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk218_component1 : compactSamplesD6Chunk218.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk218_component1_pos compactSamplesD6Chunk218_component1_neg

theorem compactSamplesD6Chunk218_component2_pos : compactSamplesD6Chunk218.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk218_component2_neg : compactSamplesD6Chunk218.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk218_component2 : compactSamplesD6Chunk218.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk218_component2_pos compactSamplesD6Chunk218_component2_neg

theorem compactSamplesD6Chunk218_component3_pos : compactSamplesD6Chunk218.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk218_component3_neg : compactSamplesD6Chunk218.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk218_component3 : compactSamplesD6Chunk218.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk218_component3_pos compactSamplesD6Chunk218_component3_neg

theorem compactSamplesD6Chunk218_checked : compactSamplesD6Chunk218.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk218_component0 compactSamplesD6Chunk218_component1 compactSamplesD6Chunk218_component2 compactSamplesD6Chunk218_component3

end Goldbach.DS6.Finite
