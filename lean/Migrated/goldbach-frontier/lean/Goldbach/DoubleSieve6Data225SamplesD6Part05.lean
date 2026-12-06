import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk009 : List (CompactSampleData 6) := [
  ⟨⟨![5066, 5436, 5520, 5576, 5632, 8770], 10⟩, ⟨⟨11750000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![2812, 3270, 3298, 3368, 3382, 5470], 6⟩, ⟨⟨11720000000, 11870000000⟩, ⟨12408888880, 12555555512⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11835555626⟩⟩⟩]

theorem compactSamplesD6Chunk009_component0_pos : compactSamplesD6Chunk009.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk009_component0_neg : compactSamplesD6Chunk009.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk009_component0 : compactSamplesD6Chunk009.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk009_component0_pos compactSamplesD6Chunk009_component0_neg

theorem compactSamplesD6Chunk009_component1_pos : compactSamplesD6Chunk009.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk009_component1_neg : compactSamplesD6Chunk009.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk009_component1 : compactSamplesD6Chunk009.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk009_component1_pos compactSamplesD6Chunk009_component1_neg

theorem compactSamplesD6Chunk009_component2_pos : compactSamplesD6Chunk009.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk009_component2_neg : compactSamplesD6Chunk009.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk009_component2 : compactSamplesD6Chunk009.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk009_component2_pos compactSamplesD6Chunk009_component2_neg

theorem compactSamplesD6Chunk009_component3_pos : compactSamplesD6Chunk009.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk009_component3_neg : compactSamplesD6Chunk009.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk009_component3 : compactSamplesD6Chunk009.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk009_component3_pos compactSamplesD6Chunk009_component3_neg

theorem compactSamplesD6Chunk009_checked : compactSamplesD6Chunk009.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk009_component0 compactSamplesD6Chunk009_component1 compactSamplesD6Chunk009_component2 compactSamplesD6Chunk009_component3

def compactSamplesD6Chunk010 : List (CompactSampleData 6) := [
  ⟨⟨![5052, 5464, 5520, 5604, 5632, 8728], 10⟩, ⟨⟨11720000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![5024, 5520, 5576, 5604, 5632, 8644], 10⟩, ⟨⟨11690000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

theorem compactSamplesD6Chunk010_component0_pos : compactSamplesD6Chunk010.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk010_component0_neg : compactSamplesD6Chunk010.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk010_component0 : compactSamplesD6Chunk010.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk010_component0_pos compactSamplesD6Chunk010_component0_neg

theorem compactSamplesD6Chunk010_component1_pos : compactSamplesD6Chunk010.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk010_component1_neg : compactSamplesD6Chunk010.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk010_component1 : compactSamplesD6Chunk010.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk010_component1_pos compactSamplesD6Chunk010_component1_neg

theorem compactSamplesD6Chunk010_component2_pos : compactSamplesD6Chunk010.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk010_component2_neg : compactSamplesD6Chunk010.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk010_component2 : compactSamplesD6Chunk010.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk010_component2_pos compactSamplesD6Chunk010_component2_neg

theorem compactSamplesD6Chunk010_component3_pos : compactSamplesD6Chunk010.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk010_component3_neg : compactSamplesD6Chunk010.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk010_component3 : compactSamplesD6Chunk010.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk010_component3_pos compactSamplesD6Chunk010_component3_neg

theorem compactSamplesD6Chunk010_checked : compactSamplesD6Chunk010.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk010_component0 compactSamplesD6Chunk010_component1 compactSamplesD6Chunk010_component2 compactSamplesD6Chunk010_component3

end Goldbach.DS6.Finite
