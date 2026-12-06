import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk065 : List (CompactSampleData 6) := [
  ⟨⟨![4684, 5080, 5168, 5212, 7840, 8016], 10⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩,
  ⟨⟨![6614, 6908, 7070, 7606, 10767, 11435], 14⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩]

theorem compactSamplesD6Chunk065_component0_pos : compactSamplesD6Chunk065.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk065_component0_neg : compactSamplesD6Chunk065.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk065_component0 : compactSamplesD6Chunk065.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk065_component0_pos compactSamplesD6Chunk065_component0_neg

theorem compactSamplesD6Chunk065_component1_pos : compactSamplesD6Chunk065.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk065_component1_neg : compactSamplesD6Chunk065.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk065_component1 : compactSamplesD6Chunk065.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk065_component1_pos compactSamplesD6Chunk065_component1_neg

theorem compactSamplesD6Chunk065_component2_pos : compactSamplesD6Chunk065.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk065_component2_neg : compactSamplesD6Chunk065.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk065_component2 : compactSamplesD6Chunk065.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk065_component2_pos compactSamplesD6Chunk065_component2_neg

theorem compactSamplesD6Chunk065_component3_pos : compactSamplesD6Chunk065.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk065_component3_neg : compactSamplesD6Chunk065.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk065_component3 : compactSamplesD6Chunk065.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk065_component3_pos compactSamplesD6Chunk065_component3_neg

theorem compactSamplesD6Chunk065_checked : compactSamplesD6Chunk065.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk065_component0 compactSamplesD6Chunk065_component1 compactSamplesD6Chunk065_component2 compactSamplesD6Chunk065_component3

def compactSamplesD6Chunk066 : List (CompactSampleData 6) := [
  ⟨⟨![7616, 7734, 7970, 8868, 12511, 12901], 16⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩,
  ⟨⟨![6614, 6827, 7151, 7606, 10605, 11597], 14⟩, ⟨⟨9460000000, 9580000000⟩, ⟨9999999994, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9604444444, 9457777832⟩⟩⟩]

theorem compactSamplesD6Chunk066_component0_pos : compactSamplesD6Chunk066.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk066_component0_neg : compactSamplesD6Chunk066.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk066_component0 : compactSamplesD6Chunk066.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk066_component0_pos compactSamplesD6Chunk066_component0_neg

theorem compactSamplesD6Chunk066_component1_pos : compactSamplesD6Chunk066.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk066_component1_neg : compactSamplesD6Chunk066.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk066_component1 : compactSamplesD6Chunk066.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk066_component1_pos compactSamplesD6Chunk066_component1_neg

theorem compactSamplesD6Chunk066_component2_pos : compactSamplesD6Chunk066.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk066_component2_neg : compactSamplesD6Chunk066.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk066_component2 : compactSamplesD6Chunk066.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk066_component2_pos compactSamplesD6Chunk066_component2_neg

theorem compactSamplesD6Chunk066_component3_pos : compactSamplesD6Chunk066.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk066_component3_neg : compactSamplesD6Chunk066.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk066_component3 : compactSamplesD6Chunk066.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk066_component3_pos compactSamplesD6Chunk066_component3_neg

theorem compactSamplesD6Chunk066_checked : compactSamplesD6Chunk066.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk066_component0 compactSamplesD6Chunk066_component1 compactSamplesD6Chunk066_component2 compactSamplesD6Chunk066_component3

end Goldbach.DS6.Finite
