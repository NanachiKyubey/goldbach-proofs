import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk089 : List (CompactSampleData 6) := [
  ⟨⟨![4402, 4458, 4472, 4514, 5456, 5498], 8⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4416, 4444, 4458, 4514, 5477, 5491], 8⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk089_component0_pos : compactSamplesD6Chunk089.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk089_component0_neg : compactSamplesD6Chunk089.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk089_component0 : compactSamplesD6Chunk089.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk089_component0_pos compactSamplesD6Chunk089_component0_neg

theorem compactSamplesD6Chunk089_component1_pos : compactSamplesD6Chunk089.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk089_component1_neg : compactSamplesD6Chunk089.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk089_component1 : compactSamplesD6Chunk089.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk089_component1_pos compactSamplesD6Chunk089_component1_neg

theorem compactSamplesD6Chunk089_component2_pos : compactSamplesD6Chunk089.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk089_component2_neg : compactSamplesD6Chunk089.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk089_component2 : compactSamplesD6Chunk089.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk089_component2_pos compactSamplesD6Chunk089_component2_neg

theorem compactSamplesD6Chunk089_component3_pos : compactSamplesD6Chunk089.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk089_component3_neg : compactSamplesD6Chunk089.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk089_component3 : compactSamplesD6Chunk089.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk089_component3_pos compactSamplesD6Chunk089_component3_neg

theorem compactSamplesD6Chunk089_checked : compactSamplesD6Chunk089.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk089_component0 compactSamplesD6Chunk089_component1 compactSamplesD6Chunk089_component2 compactSamplesD6Chunk089_component3

def compactSamplesD6Chunk090 : List (CompactSampleData 6) := [
  ⟨⟨![3312, 3340, 3368, 3382, 4064, 4134], 6⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5520, 5576, 5604, 5632, 6212, 7456], 10⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk090_component0_pos : compactSamplesD6Chunk090.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk090_component0_neg : compactSamplesD6Chunk090.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk090_component0 : compactSamplesD6Chunk090.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk090_component0_pos compactSamplesD6Chunk090_component0_neg

theorem compactSamplesD6Chunk090_component1_pos : compactSamplesD6Chunk090.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk090_component1_neg : compactSamplesD6Chunk090.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk090_component1 : compactSamplesD6Chunk090.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk090_component1_pos compactSamplesD6Chunk090_component1_neg

theorem compactSamplesD6Chunk090_component2_pos : compactSamplesD6Chunk090.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk090_component2_neg : compactSamplesD6Chunk090.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk090_component2 : compactSamplesD6Chunk090.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk090_component2_pos compactSamplesD6Chunk090_component2_neg

theorem compactSamplesD6Chunk090_component3_pos : compactSamplesD6Chunk090.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk090_component3_neg : compactSamplesD6Chunk090.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk090_component3 : compactSamplesD6Chunk090.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk090_component3_pos compactSamplesD6Chunk090_component3_neg

theorem compactSamplesD6Chunk090_checked : compactSamplesD6Chunk090.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk090_component0 compactSamplesD6Chunk090_component1 compactSamplesD6Chunk090_component2 compactSamplesD6Chunk090_component3

end Goldbach.DS6.Finite
