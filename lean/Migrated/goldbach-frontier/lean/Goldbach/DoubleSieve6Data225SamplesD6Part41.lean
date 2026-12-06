import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk081 : List (CompactSampleData 6) := [
  ⟨⟨![8582, 9384, 9496, 9552, 10818, 13368], 17⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![3256, 3284, 3312, 3382, 4148, 4218], 6⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk081_component0_pos : compactSamplesD6Chunk081.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk081_component0_neg : compactSamplesD6Chunk081.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk081_component0 : compactSamplesD6Chunk081.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk081_component0_pos compactSamplesD6Chunk081_component0_neg

theorem compactSamplesD6Chunk081_component1_pos : compactSamplesD6Chunk081.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk081_component1_neg : compactSamplesD6Chunk081.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk081_component1 : compactSamplesD6Chunk081.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk081_component1_pos compactSamplesD6Chunk081_component1_neg

theorem compactSamplesD6Chunk081_component2_pos : compactSamplesD6Chunk081.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk081_component2_neg : compactSamplesD6Chunk081.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk081_component2 : compactSamplesD6Chunk081.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk081_component2_pos compactSamplesD6Chunk081_component2_neg

theorem compactSamplesD6Chunk081_component3_pos : compactSamplesD6Chunk081.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk081_component3_neg : compactSamplesD6Chunk081.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk081_component3 : compactSamplesD6Chunk081.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk081_component3_pos compactSamplesD6Chunk081_component3_neg

theorem compactSamplesD6Chunk081_checked : compactSamplesD6Chunk081.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk081_component0 compactSamplesD6Chunk081_component1 compactSamplesD6Chunk081_component2 compactSamplesD6Chunk081_component3

def compactSamplesD6Chunk082 : List (CompactSampleData 6) := [
  ⟨⟨![3808, 3822, 3850, 3948, 4865, 4907], 7⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![3256, 3270, 3326, 3382, 4120, 4246], 6⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk082_component0_pos : compactSamplesD6Chunk082.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk082_component0_neg : compactSamplesD6Chunk082.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk082_component0 : compactSamplesD6Chunk082.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk082_component0_pos compactSamplesD6Chunk082_component0_neg

theorem compactSamplesD6Chunk082_component1_pos : compactSamplesD6Chunk082.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk082_component1_neg : compactSamplesD6Chunk082.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk082_component1 : compactSamplesD6Chunk082.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk082_component1_pos compactSamplesD6Chunk082_component1_neg

theorem compactSamplesD6Chunk082_component2_pos : compactSamplesD6Chunk082.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk082_component2_neg : compactSamplesD6Chunk082.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk082_component2 : compactSamplesD6Chunk082.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk082_component2_pos compactSamplesD6Chunk082_component2_neg

theorem compactSamplesD6Chunk082_component3_pos : compactSamplesD6Chunk082.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk082_component3_neg : compactSamplesD6Chunk082.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk082_component3 : compactSamplesD6Chunk082.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk082_component3_pos compactSamplesD6Chunk082_component3_neg

theorem compactSamplesD6Chunk082_checked : compactSamplesD6Chunk082.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk082_component0 compactSamplesD6Chunk082_component1 compactSamplesD6Chunk082_component2 compactSamplesD6Chunk082_component3

end Goldbach.DS6.Finite
