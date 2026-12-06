import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk037 : List (CompactSampleData 6) := [
  ⟨⟨![4696, 5052, 5436, 5492, 5632, 9692], 10⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11793333412⟩⟩⟩,
  ⟨⟨![2826, 2854, 3256, 3284, 3382, 5998], 6⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11782222300⟩⟩⟩]

theorem compactSamplesD6Chunk037_component0_pos : compactSamplesD6Chunk037.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk037_component0_neg : compactSamplesD6Chunk037.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk037_component0 : compactSamplesD6Chunk037.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk037_component0_pos compactSamplesD6Chunk037_component0_neg

theorem compactSamplesD6Chunk037_component1_pos : compactSamplesD6Chunk037.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk037_component1_neg : compactSamplesD6Chunk037.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk037_component1 : compactSamplesD6Chunk037.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk037_component1_pos compactSamplesD6Chunk037_component1_neg

theorem compactSamplesD6Chunk037_component2_pos : compactSamplesD6Chunk037.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk037_component2_neg : compactSamplesD6Chunk037.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk037_component2 : compactSamplesD6Chunk037.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk037_component2_pos compactSamplesD6Chunk037_component2_neg

theorem compactSamplesD6Chunk037_component3_pos : compactSamplesD6Chunk037.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk037_component3_neg : compactSamplesD6Chunk037.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk037_component3 : compactSamplesD6Chunk037.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk037_component3_pos compactSamplesD6Chunk037_component3_neg

theorem compactSamplesD6Chunk037_checked : compactSamplesD6Chunk037.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk037_component0 compactSamplesD6Chunk037_component1 compactSamplesD6Chunk037_component2 compactSamplesD6Chunk037_component3

def compactSamplesD6Chunk038 : List (CompactSampleData 6) := [
  ⟨⟨![5779, 6033, 6540, 6624, 6750, 11474], 12⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11804444524⟩⟩⟩,
  ⟨⟨![2840, 3214, 3256, 3284, 3382, 5624], 6⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11804444524⟩⟩⟩]

theorem compactSamplesD6Chunk038_component0_pos : compactSamplesD6Chunk038.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk038_component0_neg : compactSamplesD6Chunk038.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk038_component0 : compactSamplesD6Chunk038.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk038_component0_pos compactSamplesD6Chunk038_component0_neg

theorem compactSamplesD6Chunk038_component1_pos : compactSamplesD6Chunk038.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk038_component1_neg : compactSamplesD6Chunk038.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk038_component1 : compactSamplesD6Chunk038.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk038_component1_pos compactSamplesD6Chunk038_component1_neg

theorem compactSamplesD6Chunk038_component2_pos : compactSamplesD6Chunk038.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk038_component2_neg : compactSamplesD6Chunk038.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk038_component2 : compactSamplesD6Chunk038.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk038_component2_pos compactSamplesD6Chunk038_component2_neg

theorem compactSamplesD6Chunk038_component3_pos : compactSamplesD6Chunk038.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk038_component3_neg : compactSamplesD6Chunk038.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk038_component3 : compactSamplesD6Chunk038.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk038_component3_pos compactSamplesD6Chunk038_component3_neg

theorem compactSamplesD6Chunk038_checked : compactSamplesD6Chunk038.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk038_component0 compactSamplesD6Chunk038_component1 compactSamplesD6Chunk038_component2 compactSamplesD6Chunk038_component3

end Goldbach.DS6.Finite
