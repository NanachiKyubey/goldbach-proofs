import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk083 : List (CompactSampleData 6) := [
  ⟨⟨![5436, 5464, 5520, 5632, 6254, 7694], 10⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4346, 4444, 4472, 4514, 5498, 5526], 8⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk083_component0_pos : compactSamplesD6Chunk083.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk083_component0_neg : compactSamplesD6Chunk083.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk083_component0 : compactSamplesD6Chunk083.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk083_component0_pos compactSamplesD6Chunk083_component0_neg

theorem compactSamplesD6Chunk083_component1_pos : compactSamplesD6Chunk083.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk083_component1_neg : compactSamplesD6Chunk083.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk083_component1 : compactSamplesD6Chunk083.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk083_component1_pos compactSamplesD6Chunk083_component1_neg

theorem compactSamplesD6Chunk083_component2_pos : compactSamplesD6Chunk083.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk083_component2_neg : compactSamplesD6Chunk083.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk083_component2 : compactSamplesD6Chunk083.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk083_component2_pos compactSamplesD6Chunk083_component2_neg

theorem compactSamplesD6Chunk083_component3_pos : compactSamplesD6Chunk083.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk083_component3_neg : compactSamplesD6Chunk083.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk083_component3 : compactSamplesD6Chunk083.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk083_component3_pos compactSamplesD6Chunk083_component3_neg

theorem compactSamplesD6Chunk083_checked : compactSamplesD6Chunk083.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk083_component0 compactSamplesD6Chunk083_component1 compactSamplesD6Chunk083_component2 compactSamplesD6Chunk083_component3

def compactSamplesD6Chunk084 : List (CompactSampleData 6) := [
  ⟨⟨![4898, 4982, 5010, 5080, 6180, 6250], 9⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4374, 4416, 4444, 4514, 5519, 5533], 8⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk084_component0_pos : compactSamplesD6Chunk084.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk084_component0_neg : compactSamplesD6Chunk084.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk084_component0 : compactSamplesD6Chunk084.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk084_component0_pos compactSamplesD6Chunk084_component0_neg

theorem compactSamplesD6Chunk084_component1_pos : compactSamplesD6Chunk084.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk084_component1_neg : compactSamplesD6Chunk084.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk084_component1 : compactSamplesD6Chunk084.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk084_component1_pos compactSamplesD6Chunk084_component1_neg

theorem compactSamplesD6Chunk084_component2_pos : compactSamplesD6Chunk084.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk084_component2_neg : compactSamplesD6Chunk084.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk084_component2 : compactSamplesD6Chunk084.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk084_component2_pos compactSamplesD6Chunk084_component2_neg

theorem compactSamplesD6Chunk084_component3_pos : compactSamplesD6Chunk084.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk084_component3_neg : compactSamplesD6Chunk084.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk084_component3 : compactSamplesD6Chunk084.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk084_component3_pos compactSamplesD6Chunk084_component3_neg

theorem compactSamplesD6Chunk084_checked : compactSamplesD6Chunk084.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk084_component0 compactSamplesD6Chunk084_component1 compactSamplesD6Chunk084_component2 compactSamplesD6Chunk084_component3

end Goldbach.DS6.Finite
