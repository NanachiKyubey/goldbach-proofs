import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk003 : List (CompactSampleData 6) := [
  ⟨⟨![4937, 5251, 5436, 5548, 5632, 9196], 10⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11790000000⟩, ⟨12000000000, 11835555626⟩⟩⟩,
  ⟨⟨![6138, 6378, 6540, 6624, 6750, 10770], 12⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11760000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

theorem compactSamplesD6Chunk003_component0_pos : compactSamplesD6Chunk003.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk003_component0_neg : compactSamplesD6Chunk003.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk003_component0 : compactSamplesD6Chunk003.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk003_component0_pos compactSamplesD6Chunk003_component0_neg

theorem compactSamplesD6Chunk003_component1_pos : compactSamplesD6Chunk003.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk003_component1_neg : compactSamplesD6Chunk003.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk003_component1 : compactSamplesD6Chunk003.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk003_component1_pos compactSamplesD6Chunk003_component1_neg

theorem compactSamplesD6Chunk003_component2_pos : compactSamplesD6Chunk003.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk003_component2_neg : compactSamplesD6Chunk003.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk003_component2 : compactSamplesD6Chunk003.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk003_component2_pos compactSamplesD6Chunk003_component2_neg

theorem compactSamplesD6Chunk003_component3_pos : compactSamplesD6Chunk003.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk003_component3_neg : compactSamplesD6Chunk003.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk003_component3 : compactSamplesD6Chunk003.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk003_component3_pos compactSamplesD6Chunk003_component3_neg

theorem compactSamplesD6Chunk003_checked : compactSamplesD6Chunk003.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk003_component0 compactSamplesD6Chunk003_component1 compactSamplesD6Chunk003_component2 compactSamplesD6Chunk003_component3

def compactSamplesD6Chunk004 : List (CompactSampleData 6) := [
  ⟨⟨![4818, 5174, 5548, 5604, 5632, 9224], 10⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12546666624⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11808888958⟩⟩⟩,
  ⟨⟨![4853, 5223, 5520, 5576, 5632, 9196], 10⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12551111068⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11822222292⟩⟩⟩]

theorem compactSamplesD6Chunk004_component0_pos : compactSamplesD6Chunk004.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk004_component0_neg : compactSamplesD6Chunk004.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk004_component0 : compactSamplesD6Chunk004.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk004_component0_pos compactSamplesD6Chunk004_component0_neg

theorem compactSamplesD6Chunk004_component1_pos : compactSamplesD6Chunk004.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk004_component1_neg : compactSamplesD6Chunk004.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk004_component1 : compactSamplesD6Chunk004.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk004_component1_pos compactSamplesD6Chunk004_component1_neg

theorem compactSamplesD6Chunk004_component2_pos : compactSamplesD6Chunk004.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk004_component2_neg : compactSamplesD6Chunk004.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk004_component2 : compactSamplesD6Chunk004.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk004_component2_pos compactSamplesD6Chunk004_component2_neg

theorem compactSamplesD6Chunk004_component3_pos : compactSamplesD6Chunk004.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk004_component3_neg : compactSamplesD6Chunk004.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk004_component3 : compactSamplesD6Chunk004.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk004_component3_pos compactSamplesD6Chunk004_component3_neg

theorem compactSamplesD6Chunk004_checked : compactSamplesD6Chunk004.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk004_component0 compactSamplesD6Chunk004_component1 compactSamplesD6Chunk004_component2 compactSamplesD6Chunk004_component3

end Goldbach.DS6.Finite
