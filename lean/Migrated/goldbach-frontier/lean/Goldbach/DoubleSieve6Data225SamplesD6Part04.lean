import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk007 : List (CompactSampleData 6) := [
  ⟨⟨![2854, 3256, 3270, 3326, 3382, 5512], 6⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11835555626⟩⟩⟩,
  ⟨⟨![5094, 5436, 5464, 5520, 5632, 8854], 10⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11790000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

theorem compactSamplesD6Chunk007_component0_pos : compactSamplesD6Chunk007.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk007_component0_neg : compactSamplesD6Chunk007.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk007_component0 : compactSamplesD6Chunk007.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk007_component0_pos compactSamplesD6Chunk007_component0_neg

theorem compactSamplesD6Chunk007_component1_pos : compactSamplesD6Chunk007.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk007_component1_neg : compactSamplesD6Chunk007.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk007_component1 : compactSamplesD6Chunk007.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk007_component1_pos compactSamplesD6Chunk007_component1_neg

theorem compactSamplesD6Chunk007_component2_pos : compactSamplesD6Chunk007.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk007_component2_neg : compactSamplesD6Chunk007.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk007_component2 : compactSamplesD6Chunk007.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk007_component2_pos compactSamplesD6Chunk007_component2_neg

theorem compactSamplesD6Chunk007_component3_pos : compactSamplesD6Chunk007.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk007_component3_neg : compactSamplesD6Chunk007.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk007_component3 : compactSamplesD6Chunk007.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk007_component3_pos compactSamplesD6Chunk007_component3_neg

theorem compactSamplesD6Chunk007_checked : compactSamplesD6Chunk007.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk007_component0 compactSamplesD6Chunk007_component1 compactSamplesD6Chunk007_component2 compactSamplesD6Chunk007_component3

def compactSamplesD6Chunk008 : List (CompactSampleData 6) := [
  ⟨⟨![2798, 3256, 3312, 3340, 3382, 5512], 6⟩, ⟨⟨11750000000, 11870000000⟩, ⟨12408888880, 12551111068⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11822222292⟩⟩⟩,
  ⟨⟨![2826, 3256, 3298, 3354, 3382, 5484], 6⟩, ⟨⟨11750000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11835555626⟩⟩⟩]

theorem compactSamplesD6Chunk008_component0_pos : compactSamplesD6Chunk008.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk008_component0_neg : compactSamplesD6Chunk008.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk008_component0 : compactSamplesD6Chunk008.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk008_component0_pos compactSamplesD6Chunk008_component0_neg

theorem compactSamplesD6Chunk008_component1_pos : compactSamplesD6Chunk008.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk008_component1_neg : compactSamplesD6Chunk008.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk008_component1 : compactSamplesD6Chunk008.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk008_component1_pos compactSamplesD6Chunk008_component1_neg

theorem compactSamplesD6Chunk008_component2_pos : compactSamplesD6Chunk008.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk008_component2_neg : compactSamplesD6Chunk008.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk008_component2 : compactSamplesD6Chunk008.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk008_component2_pos compactSamplesD6Chunk008_component2_neg

theorem compactSamplesD6Chunk008_component3_pos : compactSamplesD6Chunk008.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk008_component3_neg : compactSamplesD6Chunk008.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk008_component3 : compactSamplesD6Chunk008.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk008_component3_pos compactSamplesD6Chunk008_component3_neg

theorem compactSamplesD6Chunk008_checked : compactSamplesD6Chunk008.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk008_component0 compactSamplesD6Chunk008_component1 compactSamplesD6Chunk008_component2 compactSamplesD6Chunk008_component3

end Goldbach.DS6.Finite
