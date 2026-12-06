import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk029 : List (CompactSampleData 6) := [
  ⟨⟨![5672, 6096, 6304, 6624, 6736, 11768], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11782222300⟩⟩⟩,
  ⟨⟨![5765, 5962, 6188, 6582, 6750, 11953], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11771111188⟩⟩⟩]

theorem compactSamplesD6Chunk029_component0_pos : compactSamplesD6Chunk029.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk029_component0_neg : compactSamplesD6Chunk029.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk029_component0 : compactSamplesD6Chunk029.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk029_component0_pos compactSamplesD6Chunk029_component0_neg

theorem compactSamplesD6Chunk029_component1_pos : compactSamplesD6Chunk029.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk029_component1_neg : compactSamplesD6Chunk029.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk029_component1 : compactSamplesD6Chunk029.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk029_component1_pos compactSamplesD6Chunk029_component1_neg

theorem compactSamplesD6Chunk029_component2_pos : compactSamplesD6Chunk029.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk029_component2_neg : compactSamplesD6Chunk029.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk029_component2 : compactSamplesD6Chunk029.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk029_component2_pos compactSamplesD6Chunk029_component2_neg

theorem compactSamplesD6Chunk029_component3_pos : compactSamplesD6Chunk029.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk029_component3_neg : compactSamplesD6Chunk029.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk029_component3 : compactSamplesD6Chunk029.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk029_component3_pos compactSamplesD6Chunk029_component3_neg

theorem compactSamplesD6Chunk029_checked : compactSamplesD6Chunk029.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk029_component0 compactSamplesD6Chunk029_component1 compactSamplesD6Chunk029_component2 compactSamplesD6Chunk029_component3

def compactSamplesD6Chunk030 : List (CompactSampleData 6) := [
  ⟨⟨![7794, 7884, 8064, 8860, 8972, 16026], 16⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11760000076⟩⟩⟩,
  ⟨⟨![5765, 6075, 6385, 6582, 6750, 11643], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11793333412⟩⟩⟩]

theorem compactSamplesD6Chunk030_component0_pos : compactSamplesD6Chunk030.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk030_component0_neg : compactSamplesD6Chunk030.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk030_component0 : compactSamplesD6Chunk030.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk030_component0_pos compactSamplesD6Chunk030_component0_neg

theorem compactSamplesD6Chunk030_component1_pos : compactSamplesD6Chunk030.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk030_component1_neg : compactSamplesD6Chunk030.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk030_component1 : compactSamplesD6Chunk030.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk030_component1_pos compactSamplesD6Chunk030_component1_neg

theorem compactSamplesD6Chunk030_component2_pos : compactSamplesD6Chunk030.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk030_component2_neg : compactSamplesD6Chunk030.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk030_component2 : compactSamplesD6Chunk030.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk030_component2_pos compactSamplesD6Chunk030_component2_neg

theorem compactSamplesD6Chunk030_component3_pos : compactSamplesD6Chunk030.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk030_component3_neg : compactSamplesD6Chunk030.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk030_component3 : compactSamplesD6Chunk030.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk030_component3_pos compactSamplesD6Chunk030_component3_neg

theorem compactSamplesD6Chunk030_checked : compactSamplesD6Chunk030.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk030_component0 compactSamplesD6Chunk030_component1 compactSamplesD6Chunk030_component2 compactSamplesD6Chunk030_component3

end Goldbach.DS6.Finite
