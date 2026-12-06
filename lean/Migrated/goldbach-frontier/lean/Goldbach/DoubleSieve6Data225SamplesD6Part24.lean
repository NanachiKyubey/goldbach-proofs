import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk047 : List (CompactSampleData 6) := [
  ⟨⟨![6096, 6276, 6624, 6736, 6882, 10586], 12⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9440000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![9057, 9964, 10140, 10354, 11429, 17456], 19⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

theorem compactSamplesD6Chunk047_component0_pos : compactSamplesD6Chunk047.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk047_component0_neg : compactSamplesD6Chunk047.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk047_component0 : compactSamplesD6Chunk047.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk047_component0_pos compactSamplesD6Chunk047_component0_neg

theorem compactSamplesD6Chunk047_component1_pos : compactSamplesD6Chunk047.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk047_component1_neg : compactSamplesD6Chunk047.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk047_component1 : compactSamplesD6Chunk047.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk047_component1_pos compactSamplesD6Chunk047_component1_neg

theorem compactSamplesD6Chunk047_component2_pos : compactSamplesD6Chunk047.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk047_component2_neg : compactSamplesD6Chunk047.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk047_component2 : compactSamplesD6Chunk047.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk047_component2_pos compactSamplesD6Chunk047_component2_neg

theorem compactSamplesD6Chunk047_component3_pos : compactSamplesD6Chunk047.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk047_component3_neg : compactSamplesD6Chunk047.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk047_component3 : compactSamplesD6Chunk047.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk047_component3_pos compactSamplesD6Chunk047_component3_neg

theorem compactSamplesD6Chunk047_checked : compactSamplesD6Chunk047.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk047_component0 compactSamplesD6Chunk047_component1 compactSamplesD6Chunk047_component2 compactSamplesD6Chunk047_component3

def compactSamplesD6Chunk048 : List (CompactSampleData 6) := [
  ⟨⟨![7296, 7800, 8071, 8248, 8936, 13649], 15⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![8971, 9493, 9611, 9974, 10601, 16150], 18⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

theorem compactSamplesD6Chunk048_component0_pos : compactSamplesD6Chunk048.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk048_component0_neg : compactSamplesD6Chunk048.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk048_component0 : compactSamplesD6Chunk048.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk048_component0_pos compactSamplesD6Chunk048_component0_neg

theorem compactSamplesD6Chunk048_component1_pos : compactSamplesD6Chunk048.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk048_component1_neg : compactSamplesD6Chunk048.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk048_component1 : compactSamplesD6Chunk048.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk048_component1_pos compactSamplesD6Chunk048_component1_neg

theorem compactSamplesD6Chunk048_component2_pos : compactSamplesD6Chunk048.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk048_component2_neg : compactSamplesD6Chunk048.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk048_component2 : compactSamplesD6Chunk048.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk048_component2_pos compactSamplesD6Chunk048_component2_neg

theorem compactSamplesD6Chunk048_component3_pos : compactSamplesD6Chunk048.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk048_component3_neg : compactSamplesD6Chunk048.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk048_component3 : compactSamplesD6Chunk048.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk048_component3_pos compactSamplesD6Chunk048_component3_neg

theorem compactSamplesD6Chunk048_checked : compactSamplesD6Chunk048.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk048_component0 compactSamplesD6Chunk048_component1 compactSamplesD6Chunk048_component2 compactSamplesD6Chunk048_component3

end Goldbach.DS6.Finite
