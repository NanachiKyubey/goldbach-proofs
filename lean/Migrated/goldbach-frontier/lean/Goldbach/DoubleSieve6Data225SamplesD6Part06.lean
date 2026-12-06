import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk011 : List (CompactSampleData 6) := [
  ⟨⟨![3256, 3270, 3284, 3312, 3382, 5096], 6⟩, ⟨⟨11750000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11820000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![3256, 3270, 3312, 3340, 3382, 5040], 6⟩, ⟨⟨11720000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11850000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

theorem compactSamplesD6Chunk011_component0_pos : compactSamplesD6Chunk011.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk011_component0_neg : compactSamplesD6Chunk011.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk011_component0 : compactSamplesD6Chunk011.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk011_component0_pos compactSamplesD6Chunk011_component0_neg

theorem compactSamplesD6Chunk011_component1_pos : compactSamplesD6Chunk011.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk011_component1_neg : compactSamplesD6Chunk011.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk011_component1 : compactSamplesD6Chunk011.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk011_component1_pos compactSamplesD6Chunk011_component1_neg

theorem compactSamplesD6Chunk011_component2_pos : compactSamplesD6Chunk011.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk011_component2_neg : compactSamplesD6Chunk011.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk011_component2 : compactSamplesD6Chunk011.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk011_component2_pos compactSamplesD6Chunk011_component2_neg

theorem compactSamplesD6Chunk011_component3_pos : compactSamplesD6Chunk011.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk011_component3_neg : compactSamplesD6Chunk011.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk011_component3 : compactSamplesD6Chunk011.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk011_component3_pos compactSamplesD6Chunk011_component3_neg

theorem compactSamplesD6Chunk011_checked : compactSamplesD6Chunk011.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk011_component0 compactSamplesD6Chunk011_component1 compactSamplesD6Chunk011_component2 compactSamplesD6Chunk011_component3

def compactSamplesD6Chunk012 : List (CompactSampleData 6) := [
  ⟨⟨![3256, 3284, 3312, 3354, 3382, 5012], 6⟩, ⟨⟨11690000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11880000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![3256, 3312, 3340, 3354, 3382, 4956], 6⟩, ⟨⟨11660000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11910000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

theorem compactSamplesD6Chunk012_component0_pos : compactSamplesD6Chunk012.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk012_component0_neg : compactSamplesD6Chunk012.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk012_component0 : compactSamplesD6Chunk012.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk012_component0_pos compactSamplesD6Chunk012_component0_neg

theorem compactSamplesD6Chunk012_component1_pos : compactSamplesD6Chunk012.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk012_component1_neg : compactSamplesD6Chunk012.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk012_component1 : compactSamplesD6Chunk012.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk012_component1_pos compactSamplesD6Chunk012_component1_neg

theorem compactSamplesD6Chunk012_component2_pos : compactSamplesD6Chunk012.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk012_component2_neg : compactSamplesD6Chunk012.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk012_component2 : compactSamplesD6Chunk012.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk012_component2_pos compactSamplesD6Chunk012_component2_neg

theorem compactSamplesD6Chunk012_component3_pos : compactSamplesD6Chunk012.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk012_component3_neg : compactSamplesD6Chunk012.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk012_component3 : compactSamplesD6Chunk012.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk012_component3_pos compactSamplesD6Chunk012_component3_neg

theorem compactSamplesD6Chunk012_checked : compactSamplesD6Chunk012.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk012_component0 compactSamplesD6Chunk012_component1 compactSamplesD6Chunk012_component2 compactSamplesD6Chunk012_component3

end Goldbach.DS6.Finite
