import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk207 : List (CompactSampleData 6) := [
  ⟨⟨![6767, 7021, 7978, 8291, 8810, 11533], 14⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4735626996⟩⟩⟩,
  ⟨⟨![3897, 4119, 4602, 4676, 5716, 5790], 8⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk207_component0_pos : compactSamplesD6Chunk207.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk207_component0_neg : compactSamplesD6Chunk207.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk207_component0 : compactSamplesD6Chunk207.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk207_component0_pos compactSamplesD6Chunk207_component0_neg

theorem compactSamplesD6Chunk207_component1_pos : compactSamplesD6Chunk207.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk207_component1_neg : compactSamplesD6Chunk207.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk207_component1 : compactSamplesD6Chunk207.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk207_component1_pos compactSamplesD6Chunk207_component1_neg

theorem compactSamplesD6Chunk207_component2_pos : compactSamplesD6Chunk207.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk207_component2_neg : compactSamplesD6Chunk207.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk207_component2 : compactSamplesD6Chunk207.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk207_component2_pos compactSamplesD6Chunk207_component2_neg

theorem compactSamplesD6Chunk207_component3_pos : compactSamplesD6Chunk207.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk207_component3_neg : compactSamplesD6Chunk207.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk207_component3 : compactSamplesD6Chunk207.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk207_component3_pos compactSamplesD6Chunk207_component3_neg

theorem compactSamplesD6Chunk207_checked : compactSamplesD6Chunk207.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk207_component0 compactSamplesD6Chunk207_component1 compactSamplesD6Chunk207_component2 compactSamplesD6Chunk207_component3

def compactSamplesD6Chunk208 : List (CompactSampleData 6) := [
  ⟨⟨![3934, 4082, 4602, 4713, 5679, 5790], 8⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![4472, 4546, 5168, 5353, 6412, 6449], 9⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk208_component0_pos : compactSamplesD6Chunk208.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk208_component0_neg : compactSamplesD6Chunk208.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk208_component0 : compactSamplesD6Chunk208.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk208_component0_pos compactSamplesD6Chunk208_component0_neg

theorem compactSamplesD6Chunk208_component1_pos : compactSamplesD6Chunk208.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk208_component1_neg : compactSamplesD6Chunk208.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk208_component1 : compactSamplesD6Chunk208.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk208_component1_pos compactSamplesD6Chunk208_component1_neg

theorem compactSamplesD6Chunk208_component2_pos : compactSamplesD6Chunk208.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk208_component2_neg : compactSamplesD6Chunk208.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk208_component2 : compactSamplesD6Chunk208.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk208_component2_pos compactSamplesD6Chunk208_component2_neg

theorem compactSamplesD6Chunk208_component3_pos : compactSamplesD6Chunk208.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk208_component3_neg : compactSamplesD6Chunk208.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk208_component3 : compactSamplesD6Chunk208.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk208_component3_pos compactSamplesD6Chunk208_component3_neg

theorem compactSamplesD6Chunk208_checked : compactSamplesD6Chunk208.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk208_component0 compactSamplesD6Chunk208_component1 compactSamplesD6Chunk208_component2 compactSamplesD6Chunk208_component3

end Goldbach.DS6.Finite
