import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk005 : List (CompactSampleData 6) := [
  ⟨⟨![4895, 5237, 5492, 5604, 5632, 9140], 10⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11835555626⟩⟩⟩,
  ⟨⟨![6096, 6364, 6624, 6708, 6750, 10658], 12⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11790000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

theorem compactSamplesD6Chunk005_component0_pos : compactSamplesD6Chunk005.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk005_component0_neg : compactSamplesD6Chunk005.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk005_component0 : compactSamplesD6Chunk005.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk005_component0_pos compactSamplesD6Chunk005_component0_neg

theorem compactSamplesD6Chunk005_component1_pos : compactSamplesD6Chunk005.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk005_component1_neg : compactSamplesD6Chunk005.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk005_component1 : compactSamplesD6Chunk005.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk005_component1_pos compactSamplesD6Chunk005_component1_neg

theorem compactSamplesD6Chunk005_component2_pos : compactSamplesD6Chunk005.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk005_component2_neg : compactSamplesD6Chunk005.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk005_component2 : compactSamplesD6Chunk005.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk005_component2_pos compactSamplesD6Chunk005_component2_neg

theorem compactSamplesD6Chunk005_component3_pos : compactSamplesD6Chunk005.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk005_component3_neg : compactSamplesD6Chunk005.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk005_component3 : compactSamplesD6Chunk005.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk005_component3_pos compactSamplesD6Chunk005_component3_neg

theorem compactSamplesD6Chunk005_checked : compactSamplesD6Chunk005.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk005_component0 compactSamplesD6Chunk005_component1 compactSamplesD6Chunk005_component2 compactSamplesD6Chunk005_component3

def compactSamplesD6Chunk006 : List (CompactSampleData 6) := [
  ⟨⟨![3740, 4360, 4374, 4402, 4514, 7410], 8⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12546666624⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11808888958⟩⟩⟩,
  ⟨⟨![2826, 3256, 3284, 3312, 3382, 5540], 6⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12551111068⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11822222292⟩⟩⟩]

theorem compactSamplesD6Chunk006_component0_pos : compactSamplesD6Chunk006.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk006_component0_neg : compactSamplesD6Chunk006.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk006_component0 : compactSamplesD6Chunk006.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk006_component0_pos compactSamplesD6Chunk006_component0_neg

theorem compactSamplesD6Chunk006_component1_pos : compactSamplesD6Chunk006.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk006_component1_neg : compactSamplesD6Chunk006.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk006_component1 : compactSamplesD6Chunk006.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk006_component1_pos compactSamplesD6Chunk006_component1_neg

theorem compactSamplesD6Chunk006_component2_pos : compactSamplesD6Chunk006.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk006_component2_neg : compactSamplesD6Chunk006.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk006_component2 : compactSamplesD6Chunk006.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk006_component2_pos compactSamplesD6Chunk006_component2_neg

theorem compactSamplesD6Chunk006_component3_pos : compactSamplesD6Chunk006.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk006_component3_neg : compactSamplesD6Chunk006.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk006_component3 : compactSamplesD6Chunk006.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk006_component3_pos compactSamplesD6Chunk006_component3_neg

theorem compactSamplesD6Chunk006_checked : compactSamplesD6Chunk006.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk006_component0 compactSamplesD6Chunk006_component1 compactSamplesD6Chunk006_component2 compactSamplesD6Chunk006_component3

end Goldbach.DS6.Finite
