import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk045 : List (CompactSampleData 6) := [
  ⟨⟨![8773, 8925, 9110, 9352, 9767, 15273], 17⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9420000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5702, 5970, 6666, 6750, 7060, 11052], 12⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9453849258⟩⟩⟩]

theorem compactSamplesD6Chunk045_component0_pos : compactSamplesD6Chunk045.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk045_component0_neg : compactSamplesD6Chunk045.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk045_component0 : compactSamplesD6Chunk045.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk045_component0_pos compactSamplesD6Chunk045_component0_neg

theorem compactSamplesD6Chunk045_component1_pos : compactSamplesD6Chunk045.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk045_component1_neg : compactSamplesD6Chunk045.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk045_component1 : compactSamplesD6Chunk045.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk045_component1_pos compactSamplesD6Chunk045_component1_neg

theorem compactSamplesD6Chunk045_component2_pos : compactSamplesD6Chunk045.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk045_component2_neg : compactSamplesD6Chunk045.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk045_component2 : compactSamplesD6Chunk045.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk045_component2_pos compactSamplesD6Chunk045_component2_neg

theorem compactSamplesD6Chunk045_component3_pos : compactSamplesD6Chunk045.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk045_component3_neg : compactSamplesD6Chunk045.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk045_component3 : compactSamplesD6Chunk045.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk045_component3_pos compactSamplesD6Chunk045_component3_neg

theorem compactSamplesD6Chunk045_checked : compactSamplesD6Chunk045.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk045_component0 compactSamplesD6Chunk045_component1 compactSamplesD6Chunk045_component2 compactSamplesD6Chunk045_component3

def compactSamplesD6Chunk046 : List (CompactSampleData 6) := [
  ⟨⟨![6783, 7065, 7728, 7840, 8250, 12734], 14⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![5948, 6202, 6582, 6750, 6919, 10799], 12⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9470000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

theorem compactSamplesD6Chunk046_component0_pos : compactSamplesD6Chunk046.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk046_component0_neg : compactSamplesD6Chunk046.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk046_component0 : compactSamplesD6Chunk046.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk046_component0_pos compactSamplesD6Chunk046_component0_neg

theorem compactSamplesD6Chunk046_component1_pos : compactSamplesD6Chunk046.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk046_component1_neg : compactSamplesD6Chunk046.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk046_component1 : compactSamplesD6Chunk046.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk046_component1_pos compactSamplesD6Chunk046_component1_neg

theorem compactSamplesD6Chunk046_component2_pos : compactSamplesD6Chunk046.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk046_component2_neg : compactSamplesD6Chunk046.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk046_component2 : compactSamplesD6Chunk046.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk046_component2_pos compactSamplesD6Chunk046_component2_neg

theorem compactSamplesD6Chunk046_component3_pos : compactSamplesD6Chunk046.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk046_component3_neg : compactSamplesD6Chunk046.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk046_component3 : compactSamplesD6Chunk046.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk046_component3_pos compactSamplesD6Chunk046_component3_neg

theorem compactSamplesD6Chunk046_checked : compactSamplesD6Chunk046.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk046_component0 compactSamplesD6Chunk046_component1 compactSamplesD6Chunk046_component2 compactSamplesD6Chunk046_component3

end Goldbach.DS6.Finite
