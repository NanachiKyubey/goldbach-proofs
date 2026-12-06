import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk013 : List (CompactSampleData 6) := [
  ⟨⟨![3270, 3284, 3312, 3368, 3382, 4984], 6⟩, ⟨⟨11660000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11910000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![3270, 3312, 3340, 3368, 3382, 4928], 6⟩, ⟨⟨11630000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11940000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

theorem compactSamplesD6Chunk013_component0_pos : compactSamplesD6Chunk013.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk013_component0_neg : compactSamplesD6Chunk013.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk013_component0 : compactSamplesD6Chunk013.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk013_component0_pos compactSamplesD6Chunk013_component0_neg

theorem compactSamplesD6Chunk013_component1_pos : compactSamplesD6Chunk013.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk013_component1_neg : compactSamplesD6Chunk013.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk013_component1 : compactSamplesD6Chunk013.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk013_component1_pos compactSamplesD6Chunk013_component1_neg

theorem compactSamplesD6Chunk013_component2_pos : compactSamplesD6Chunk013.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk013_component2_neg : compactSamplesD6Chunk013.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk013_component2 : compactSamplesD6Chunk013.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk013_component2_pos compactSamplesD6Chunk013_component2_neg

theorem compactSamplesD6Chunk013_component3_pos : compactSamplesD6Chunk013.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk013_component3_neg : compactSamplesD6Chunk013.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk013_component3 : compactSamplesD6Chunk013.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk013_component3_pos compactSamplesD6Chunk013_component3_neg

theorem compactSamplesD6Chunk013_checked : compactSamplesD6Chunk013.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk013_component0 compactSamplesD6Chunk013_component1 compactSamplesD6Chunk013_component2 compactSamplesD6Chunk013_component3

def compactSamplesD6Chunk014 : List (CompactSampleData 6) := [
  ⟨⟨![3284, 3312, 3354, 3368, 3382, 4900], 6⟩, ⟨⟨11600000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 11970000000⟩, ⟨12000000000, 11848888960⟩⟩⟩,
  ⟨⟨![3312, 3340, 3354, 3368, 3382, 4844], 6⟩, ⟨⟨11570000000, 11870000000⟩, ⟨12408888880, 12559999956⟩, ⟨12000000000, 12000000000⟩, ⟨12000000000, 11848888960⟩⟩⟩]

theorem compactSamplesD6Chunk014_component0_pos : compactSamplesD6Chunk014.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk014_component0_neg : compactSamplesD6Chunk014.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk014_component0 : compactSamplesD6Chunk014.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk014_component0_pos compactSamplesD6Chunk014_component0_neg

theorem compactSamplesD6Chunk014_component1_pos : compactSamplesD6Chunk014.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk014_component1_neg : compactSamplesD6Chunk014.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk014_component1 : compactSamplesD6Chunk014.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk014_component1_pos compactSamplesD6Chunk014_component1_neg

theorem compactSamplesD6Chunk014_component2_pos : compactSamplesD6Chunk014.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk014_component2_neg : compactSamplesD6Chunk014.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk014_component2 : compactSamplesD6Chunk014.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk014_component2_pos compactSamplesD6Chunk014_component2_neg

theorem compactSamplesD6Chunk014_component3_pos : compactSamplesD6Chunk014.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk014_component3_neg : compactSamplesD6Chunk014.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk014_component3 : compactSamplesD6Chunk014.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk014_component3_pos compactSamplesD6Chunk014_component3_neg

theorem compactSamplesD6Chunk014_checked : compactSamplesD6Chunk014.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk014_component0 compactSamplesD6Chunk014_component1 compactSamplesD6Chunk014_component2 compactSamplesD6Chunk014_component3

end Goldbach.DS6.Finite
