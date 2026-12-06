import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk001 : List (CompactSampleData 6) := [
  ⟨⟨![9930, 10064, 10131, 10265, 10512, 17498], 19⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11700000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![10195, 10449, 10576, 11110, 11250, 18420], 20⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11760000000⟩, ⟨12000000000, 11835555626⟩⟩⟩]

theorem compactSamplesD6Chunk001_component0_pos : compactSamplesD6Chunk001.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk001_component0_neg : compactSamplesD6Chunk001.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk001_component0 : compactSamplesD6Chunk001.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk001_component0_pos compactSamplesD6Chunk001_component0_neg

theorem compactSamplesD6Chunk001_component1_pos : compactSamplesD6Chunk001.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk001_component1_neg : compactSamplesD6Chunk001.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk001_component1 : compactSamplesD6Chunk001.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk001_component1_pos compactSamplesD6Chunk001_component1_neg

theorem compactSamplesD6Chunk001_component2_pos : compactSamplesD6Chunk001.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk001_component2_neg : compactSamplesD6Chunk001.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk001_component2 : compactSamplesD6Chunk001.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk001_component2_pos compactSamplesD6Chunk001_component2_neg

theorem compactSamplesD6Chunk001_component3_pos : compactSamplesD6Chunk001.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk001_component3_neg : compactSamplesD6Chunk001.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk001_component3 : compactSamplesD6Chunk001.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk001_component3_pos compactSamplesD6Chunk001_component3_neg

theorem compactSamplesD6Chunk001_checked : compactSamplesD6Chunk001.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk001_component0 compactSamplesD6Chunk001_component1 compactSamplesD6Chunk001_component2 compactSamplesD6Chunk001_component3

def compactSamplesD6Chunk002 : List (CompactSampleData 6) := [
  ⟨⟨![9318, 9498, 9588, 9936, 10104, 16356], 18⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11730000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![4895, 5237, 5464, 5520, 5632, 9252], 10⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12408888880, 12551111068⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11822222292⟩⟩⟩]

theorem compactSamplesD6Chunk002_component0_pos : compactSamplesD6Chunk002.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk002_component0_neg : compactSamplesD6Chunk002.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk002_component0 : compactSamplesD6Chunk002.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk002_component0_pos compactSamplesD6Chunk002_component0_neg

theorem compactSamplesD6Chunk002_component1_pos : compactSamplesD6Chunk002.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk002_component1_neg : compactSamplesD6Chunk002.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk002_component1 : compactSamplesD6Chunk002.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk002_component1_pos compactSamplesD6Chunk002_component1_neg

theorem compactSamplesD6Chunk002_component2_pos : compactSamplesD6Chunk002.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk002_component2_neg : compactSamplesD6Chunk002.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk002_component2 : compactSamplesD6Chunk002.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk002_component2_pos compactSamplesD6Chunk002_component2_neg

theorem compactSamplesD6Chunk002_component3_pos : compactSamplesD6Chunk002.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk002_component3_neg : compactSamplesD6Chunk002.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk002_component3 : compactSamplesD6Chunk002.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk002_component3_pos compactSamplesD6Chunk002_component3_neg

theorem compactSamplesD6Chunk002_checked : compactSamplesD6Chunk002.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk002_component0 compactSamplesD6Chunk002_component1 compactSamplesD6Chunk002_component2 compactSamplesD6Chunk002_component3

end Goldbach.DS6.Finite
