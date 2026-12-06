import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk067 : List (CompactSampleData 6) := [
  ⟨⟨![11372, 11798, 12122, 12976, 16981, 21151], 24⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩,
  ⟨⟨![5672, 6200, 6624, 6736, 8880, 9088], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

theorem compactSamplesD6Chunk067_component0_pos : compactSamplesD6Chunk067.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk067_component0_neg : compactSamplesD6Chunk067.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk067_component0 : compactSamplesD6Chunk067.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk067_component0_pos compactSamplesD6Chunk067_component0_neg

theorem compactSamplesD6Chunk067_component1_pos : compactSamplesD6Chunk067.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk067_component1_neg : compactSamplesD6Chunk067.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk067_component1 : compactSamplesD6Chunk067.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk067_component1_pos compactSamplesD6Chunk067_component1_neg

theorem compactSamplesD6Chunk067_component2_pos : compactSamplesD6Chunk067.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk067_component2_neg : compactSamplesD6Chunk067.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk067_component2 : compactSamplesD6Chunk067.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk067_component2_pos compactSamplesD6Chunk067_component2_neg

theorem compactSamplesD6Chunk067_component3_pos : compactSamplesD6Chunk067.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk067_component3_neg : compactSamplesD6Chunk067.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk067_component3 : compactSamplesD6Chunk067.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk067_component3_pos compactSamplesD6Chunk067_component3_neg

theorem compactSamplesD6Chunk067_checked : compactSamplesD6Chunk067.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk067_component0 compactSamplesD6Chunk067_component1 compactSamplesD6Chunk067_component2 compactSamplesD6Chunk067_component3

def compactSamplesD6Chunk068 : List (CompactSampleData 6) := [
  ⟨⟨![5709, 6075, 6582, 6750, 8859, 9225], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![4818, 4874, 5464, 5632, 7578, 7634], 10⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

theorem compactSamplesD6Chunk068_component0_pos : compactSamplesD6Chunk068.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk068_component0_neg : compactSamplesD6Chunk068.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk068_component0 : compactSamplesD6Chunk068.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk068_component0_pos compactSamplesD6Chunk068_component0_neg

theorem compactSamplesD6Chunk068_component1_pos : compactSamplesD6Chunk068.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk068_component1_neg : compactSamplesD6Chunk068.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk068_component1 : compactSamplesD6Chunk068.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk068_component1_pos compactSamplesD6Chunk068_component1_neg

theorem compactSamplesD6Chunk068_component2_pos : compactSamplesD6Chunk068.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk068_component2_neg : compactSamplesD6Chunk068.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk068_component2 : compactSamplesD6Chunk068.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk068_component2_pos compactSamplesD6Chunk068_component2_neg

theorem compactSamplesD6Chunk068_component3_pos : compactSamplesD6Chunk068.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk068_component3_neg : compactSamplesD6Chunk068.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk068_component3 : compactSamplesD6Chunk068.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk068_component3_pos compactSamplesD6Chunk068_component3_neg

theorem compactSamplesD6Chunk068_checked : compactSamplesD6Chunk068.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk068_component0 compactSamplesD6Chunk068_component1 compactSamplesD6Chunk068_component2 compactSamplesD6Chunk068_component3

end Goldbach.DS6.Finite
