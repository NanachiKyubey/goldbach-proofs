import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk087 : List (CompactSampleData 6) := [
  ⟨⟨![4388, 4416, 4458, 4514, 5505, 5519], 8⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![3822, 3850, 3934, 3948, 4760, 4886], 7⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk087_component0_pos : compactSamplesD6Chunk087.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk087_component0_neg : compactSamplesD6Chunk087.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk087_component0 : compactSamplesD6Chunk087.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk087_component0_pos compactSamplesD6Chunk087_component0_neg

theorem compactSamplesD6Chunk087_component1_pos : compactSamplesD6Chunk087.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk087_component1_neg : compactSamplesD6Chunk087.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk087_component1 : compactSamplesD6Chunk087.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk087_component1_pos compactSamplesD6Chunk087_component1_neg

theorem compactSamplesD6Chunk087_component2_pos : compactSamplesD6Chunk087.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk087_component2_neg : compactSamplesD6Chunk087.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk087_component2 : compactSamplesD6Chunk087.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk087_component2_pos compactSamplesD6Chunk087_component2_neg

theorem compactSamplesD6Chunk087_component3_pos : compactSamplesD6Chunk087.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk087_component3_neg : compactSamplesD6Chunk087.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk087_component3 : compactSamplesD6Chunk087.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk087_component3_pos compactSamplesD6Chunk087_component3_neg

theorem compactSamplesD6Chunk087_checked : compactSamplesD6Chunk087.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk087_component0 compactSamplesD6Chunk087_component1 compactSamplesD6Chunk087_component2 compactSamplesD6Chunk087_component3

def compactSamplesD6Chunk088 : List (CompactSampleData 6) := [
  ⟨⟨![5464, 5520, 5604, 5632, 6212, 7568], 10⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4388, 4472, 4486, 4514, 5456, 5484], 8⟩, ⟨⟨9320000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk088_component0_pos : compactSamplesD6Chunk088.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk088_component0_neg : compactSamplesD6Chunk088.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk088_component0 : compactSamplesD6Chunk088.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk088_component0_pos compactSamplesD6Chunk088_component0_neg

theorem compactSamplesD6Chunk088_component1_pos : compactSamplesD6Chunk088.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk088_component1_neg : compactSamplesD6Chunk088.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk088_component1 : compactSamplesD6Chunk088.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk088_component1_pos compactSamplesD6Chunk088_component1_neg

theorem compactSamplesD6Chunk088_component2_pos : compactSamplesD6Chunk088.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk088_component2_neg : compactSamplesD6Chunk088.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk088_component2 : compactSamplesD6Chunk088.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk088_component2_pos compactSamplesD6Chunk088_component2_neg

theorem compactSamplesD6Chunk088_component3_pos : compactSamplesD6Chunk088.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk088_component3_neg : compactSamplesD6Chunk088.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk088_component3 : compactSamplesD6Chunk088.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk088_component3_pos compactSamplesD6Chunk088_component3_neg

theorem compactSamplesD6Chunk088_checked : compactSamplesD6Chunk088.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk088_component0 compactSamplesD6Chunk088_component1 compactSamplesD6Chunk088_component2 compactSamplesD6Chunk088_component3

end Goldbach.DS6.Finite
