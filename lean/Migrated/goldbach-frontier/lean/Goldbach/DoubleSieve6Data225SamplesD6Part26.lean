import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk051 : List (CompactSampleData 6) := [
  ⟨⟨![4696, 5436, 5492, 5632, 6002, 8742], 10⟩, ⟨⟨9430000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![5920, 6540, 6624, 6750, 7060, 10306], 12⟩, ⟨⟨9430000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9490000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk051_component0_pos : compactSamplesD6Chunk051.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk051_component0_neg : compactSamplesD6Chunk051.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk051_component0 : compactSamplesD6Chunk051.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk051_component0_pos compactSamplesD6Chunk051_component0_neg

theorem compactSamplesD6Chunk051_component1_pos : compactSamplesD6Chunk051.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk051_component1_neg : compactSamplesD6Chunk051.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk051_component1 : compactSamplesD6Chunk051.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk051_component1_pos compactSamplesD6Chunk051_component1_neg

theorem compactSamplesD6Chunk051_component2_pos : compactSamplesD6Chunk051.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk051_component2_neg : compactSamplesD6Chunk051.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk051_component2 : compactSamplesD6Chunk051.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk051_component2_pos compactSamplesD6Chunk051_component2_neg

theorem compactSamplesD6Chunk051_component3_pos : compactSamplesD6Chunk051.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk051_component3_neg : compactSamplesD6Chunk051.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk051_component3 : compactSamplesD6Chunk051.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk051_component3_pos compactSamplesD6Chunk051_component3_neg

theorem compactSamplesD6Chunk051_checked : compactSamplesD6Chunk051.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk051_component0 compactSamplesD6Chunk051_component1 compactSamplesD6Chunk051_component2 compactSamplesD6Chunk051_component3

def compactSamplesD6Chunk052 : List (CompactSampleData 6) := [
  ⟨⟨![5864, 6624, 6708, 6750, 7088, 10166], 12⟩, ⟨⟨9410000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![9502, 10431, 10565, 10874, 15159, 15469], 20⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

theorem compactSamplesD6Chunk052_component0_pos : compactSamplesD6Chunk052.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk052_component0_neg : compactSamplesD6Chunk052.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk052_component0 : compactSamplesD6Chunk052.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk052_component0_pos compactSamplesD6Chunk052_component0_neg

theorem compactSamplesD6Chunk052_component1_pos : compactSamplesD6Chunk052.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk052_component1_neg : compactSamplesD6Chunk052.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk052_component1 : compactSamplesD6Chunk052.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk052_component1_pos compactSamplesD6Chunk052_component1_neg

theorem compactSamplesD6Chunk052_component2_pos : compactSamplesD6Chunk052.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk052_component2_neg : compactSamplesD6Chunk052.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk052_component2 : compactSamplesD6Chunk052.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk052_component2_pos compactSamplesD6Chunk052_component2_neg

theorem compactSamplesD6Chunk052_component3_pos : compactSamplesD6Chunk052.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk052_component3_neg : compactSamplesD6Chunk052.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk052_component3 : compactSamplesD6Chunk052.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk052_component3_pos compactSamplesD6Chunk052_component3_neg

theorem compactSamplesD6Chunk052_checked : compactSamplesD6Chunk052.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk052_component0 compactSamplesD6Chunk052_component1 compactSamplesD6Chunk052_component2 compactSamplesD6Chunk052_component3

end Goldbach.DS6.Finite
