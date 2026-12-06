import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk033 : List (CompactSampleData 6) := [
  ⟨⟨![5962, 6188, 6385, 6582, 6750, 11333], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11790000000⟩, ⟨12002222222, 11815555636⟩⟩⟩,
  ⟨⟨![9144, 9352, 9456, 9936, 10104, 16808], 18⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11760000000⟩, ⟨12002222222, 11826666748⟩⟩⟩]

theorem compactSamplesD6Chunk033_component0_pos : compactSamplesD6Chunk033.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk033_component0_neg : compactSamplesD6Chunk033.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk033_component0 : compactSamplesD6Chunk033.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk033_component0_pos compactSamplesD6Chunk033_component0_neg

theorem compactSamplesD6Chunk033_component1_pos : compactSamplesD6Chunk033.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk033_component1_neg : compactSamplesD6Chunk033.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk033_component1 : compactSamplesD6Chunk033.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk033_component1_pos compactSamplesD6Chunk033_component1_neg

theorem compactSamplesD6Chunk033_component2_pos : compactSamplesD6Chunk033.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk033_component2_neg : compactSamplesD6Chunk033.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk033_component2 : compactSamplesD6Chunk033.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk033_component2_pos compactSamplesD6Chunk033_component2_neg

theorem compactSamplesD6Chunk033_component3_pos : compactSamplesD6Chunk033.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk033_component3_neg : compactSamplesD6Chunk033.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk033_component3 : compactSamplesD6Chunk033.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk033_component3_pos compactSamplesD6Chunk033_component3_neg

theorem compactSamplesD6Chunk033_checked : compactSamplesD6Chunk033.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk033_component0 compactSamplesD6Chunk033_component1 compactSamplesD6Chunk033_component2 compactSamplesD6Chunk033_component3

def compactSamplesD6Chunk034 : List (CompactSampleData 6) := [
  ⟨⟨![4696, 4902, 5202, 5464, 5632, 10104], 10⟩, ⟨⟨11870000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11766666742⟩⟩⟩,
  ⟨⟨![8678, 8805, 9059, 9894, 10118, 18246], 18⟩, ⟨⟨11870000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11755555630⟩⟩⟩]

theorem compactSamplesD6Chunk034_component0_pos : compactSamplesD6Chunk034.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk034_component0_neg : compactSamplesD6Chunk034.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk034_component0 : compactSamplesD6Chunk034.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk034_component0_pos compactSamplesD6Chunk034_component0_neg

theorem compactSamplesD6Chunk034_component1_pos : compactSamplesD6Chunk034.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk034_component1_neg : compactSamplesD6Chunk034.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk034_component1 : compactSamplesD6Chunk034.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk034_component1_pos compactSamplesD6Chunk034_component1_neg

theorem compactSamplesD6Chunk034_component2_pos : compactSamplesD6Chunk034.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk034_component2_neg : compactSamplesD6Chunk034.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk034_component2 : compactSamplesD6Chunk034.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk034_component2_pos compactSamplesD6Chunk034_component2_neg

theorem compactSamplesD6Chunk034_component3_pos : compactSamplesD6Chunk034.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk034_component3_neg : compactSamplesD6Chunk034.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk034_component3 : compactSamplesD6Chunk034.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk034_component3_pos compactSamplesD6Chunk034_component3_neg

theorem compactSamplesD6Chunk034_checked : compactSamplesD6Chunk034.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk034_component0 compactSamplesD6Chunk034_component1 compactSamplesD6Chunk034_component2 compactSamplesD6Chunk034_component3

end Goldbach.DS6.Finite
