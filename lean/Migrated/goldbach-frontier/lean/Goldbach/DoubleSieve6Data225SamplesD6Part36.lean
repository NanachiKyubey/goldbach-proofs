import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk071 : List (CompactSampleData 6) := [
  ⟨⟨![4029, 4085, 4346, 4514, 5885, 5941], 8⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![6398, 6754, 7148, 7316, 9133, 10051], 13⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

theorem compactSamplesD6Chunk071_component0_pos : compactSamplesD6Chunk071.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk071_component0_neg : compactSamplesD6Chunk071.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk071_component0 : compactSamplesD6Chunk071.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk071_component0_pos compactSamplesD6Chunk071_component0_neg

theorem compactSamplesD6Chunk071_component1_pos : compactSamplesD6Chunk071.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk071_component1_neg : compactSamplesD6Chunk071.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk071_component1 : compactSamplesD6Chunk071.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk071_component1_pos compactSamplesD6Chunk071_component1_neg

theorem compactSamplesD6Chunk071_component2_pos : compactSamplesD6Chunk071.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk071_component2_neg : compactSamplesD6Chunk071.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk071_component2 : compactSamplesD6Chunk071.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk071_component2_pos compactSamplesD6Chunk071_component2_neg

theorem compactSamplesD6Chunk071_component3_pos : compactSamplesD6Chunk071.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk071_component3_neg : compactSamplesD6Chunk071.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk071_component3 : compactSamplesD6Chunk071.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk071_component3_pos compactSamplesD6Chunk071_component3_neg

theorem compactSamplesD6Chunk071_checked : compactSamplesD6Chunk071.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk071_component0 compactSamplesD6Chunk071_component1 compactSamplesD6Chunk071_component2 compactSamplesD6Chunk071_component3

def compactSamplesD6Chunk072 : List (CompactSampleData 6) := [
  ⟨⟨![7818, 8382, 8776, 9000, 10435, 13189], 16⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![5950, 6422, 6624, 6736, 8644, 8824], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk072_component0_pos : compactSamplesD6Chunk072.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk072_component0_neg : compactSamplesD6Chunk072.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk072_component0 : compactSamplesD6Chunk072.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk072_component0_pos compactSamplesD6Chunk072_component0_neg

theorem compactSamplesD6Chunk072_component1_pos : compactSamplesD6Chunk072.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk072_component1_neg : compactSamplesD6Chunk072.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk072_component1 : compactSamplesD6Chunk072.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk072_component1_pos compactSamplesD6Chunk072_component1_neg

theorem compactSamplesD6Chunk072_component2_pos : compactSamplesD6Chunk072.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk072_component2_neg : compactSamplesD6Chunk072.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk072_component2 : compactSamplesD6Chunk072.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk072_component2_pos compactSamplesD6Chunk072_component2_neg

theorem compactSamplesD6Chunk072_component3_pos : compactSamplesD6Chunk072.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk072_component3_neg : compactSamplesD6Chunk072.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk072_component3 : compactSamplesD6Chunk072.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk072_component3_pos compactSamplesD6Chunk072_component3_neg

theorem compactSamplesD6Chunk072_checked : compactSamplesD6Chunk072.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk072_component0 compactSamplesD6Chunk072_component1 compactSamplesD6Chunk072_component2 compactSamplesD6Chunk072_component3

end Goldbach.DS6.Finite
