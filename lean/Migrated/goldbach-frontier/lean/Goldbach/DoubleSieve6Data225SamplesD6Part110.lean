import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk219 : List (CompactSampleData 6) := [
  ⟨⟨![2971, 2999, 3410, 3667, 3695, 4858], 6⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4735626996⟩⟩⟩,
  ⟨⟨![6306, 6711, 7524, 8260, 8595, 9404], 13⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk219_component0_pos : compactSamplesD6Chunk219.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk219_component0_neg : compactSamplesD6Chunk219.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk219_component0 : compactSamplesD6Chunk219.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk219_component0_pos compactSamplesD6Chunk219_component0_neg

theorem compactSamplesD6Chunk219_component1_pos : compactSamplesD6Chunk219.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk219_component1_neg : compactSamplesD6Chunk219.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk219_component1 : compactSamplesD6Chunk219.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk219_component1_pos compactSamplesD6Chunk219_component1_neg

theorem compactSamplesD6Chunk219_component2_pos : compactSamplesD6Chunk219.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk219_component2_neg : compactSamplesD6Chunk219.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk219_component2 : compactSamplesD6Chunk219.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk219_component2_pos compactSamplesD6Chunk219_component2_neg

theorem compactSamplesD6Chunk219_component3_pos : compactSamplesD6Chunk219.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk219_component3_neg : compactSamplesD6Chunk219.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk219_component3 : compactSamplesD6Chunk219.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk219_component3_pos compactSamplesD6Chunk219_component3_neg

theorem compactSamplesD6Chunk219_checked : compactSamplesD6Chunk219.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk219_component0 compactSamplesD6Chunk219_component1 compactSamplesD6Chunk219_component2 compactSamplesD6Chunk219_component3

def compactSamplesD6Chunk220 : List (CompactSampleData 6) := [
  ⟨⟨![11338, 11708, 13388, 14975, 15533, 15858], 23⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![9428, 9690, 11042, 11799, 12208, 14233], 19⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk220_component0_pos : compactSamplesD6Chunk220.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk220_component0_neg : compactSamplesD6Chunk220.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk220_component0 : compactSamplesD6Chunk220.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk220_component0_pos compactSamplesD6Chunk220_component0_neg

theorem compactSamplesD6Chunk220_component1_pos : compactSamplesD6Chunk220.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk220_component1_neg : compactSamplesD6Chunk220.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk220_component1 : compactSamplesD6Chunk220.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk220_component1_pos compactSamplesD6Chunk220_component1_neg

theorem compactSamplesD6Chunk220_component2_pos : compactSamplesD6Chunk220.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk220_component2_neg : compactSamplesD6Chunk220.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk220_component2 : compactSamplesD6Chunk220.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk220_component2_pos compactSamplesD6Chunk220_component2_neg

theorem compactSamplesD6Chunk220_component3_pos : compactSamplesD6Chunk220.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk220_component3_neg : compactSamplesD6Chunk220.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk220_component3 : compactSamplesD6Chunk220.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk220_component3_pos compactSamplesD6Chunk220_component3_neg

theorem compactSamplesD6Chunk220_checked : compactSamplesD6Chunk220.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk220_component0 compactSamplesD6Chunk220_component1 compactSamplesD6Chunk220_component2 compactSamplesD6Chunk220_component3

end Goldbach.DS6.Finite
