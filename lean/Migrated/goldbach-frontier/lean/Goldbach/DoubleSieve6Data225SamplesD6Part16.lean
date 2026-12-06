import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk031 : List (CompactSampleData 6) := [
  ⟨⟨![5352, 5408, 5768, 6002, 6198, 10872], 11⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11782222300⟩⟩⟩,
  ⟨⟨![5860, 6040, 6422, 6624, 6736, 11518], 12⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11804444524⟩⟩⟩]

theorem compactSamplesD6Chunk031_component0_pos : compactSamplesD6Chunk031.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk031_component0_neg : compactSamplesD6Chunk031.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk031_component0 : compactSamplesD6Chunk031.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk031_component0_pos compactSamplesD6Chunk031_component0_neg

theorem compactSamplesD6Chunk031_component1_pos : compactSamplesD6Chunk031.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk031_component1_neg : compactSamplesD6Chunk031.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk031_component1 : compactSamplesD6Chunk031.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk031_component1_pos compactSamplesD6Chunk031_component1_neg

theorem compactSamplesD6Chunk031_component2_pos : compactSamplesD6Chunk031.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk031_component2_neg : compactSamplesD6Chunk031.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk031_component2 : compactSamplesD6Chunk031.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk031_component2_pos compactSamplesD6Chunk031_component2_neg

theorem compactSamplesD6Chunk031_component3_pos : compactSamplesD6Chunk031.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk031_component3_neg : compactSamplesD6Chunk031.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk031_component3 : compactSamplesD6Chunk031.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk031_component3_pos compactSamplesD6Chunk031_component3_neg

theorem compactSamplesD6Chunk031_checked : compactSamplesD6Chunk031.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk031_component0 compactSamplesD6Chunk031_component1 compactSamplesD6Chunk031_component2 compactSamplesD6Chunk031_component3

def compactSamplesD6Chunk032 : List (CompactSampleData 6) := [
  ⟨⟨![4888, 5216, 5272, 5464, 5632, 9528], 10⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11804444524⟩⟩⟩,
  ⟨⟨![3013, 3041, 3069, 3270, 3382, 5825], 6⟩, ⟨⟨11840000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11793333412⟩⟩⟩]

theorem compactSamplesD6Chunk032_component0_pos : compactSamplesD6Chunk032.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk032_component0_neg : compactSamplesD6Chunk032.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk032_component0 : compactSamplesD6Chunk032.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk032_component0_pos compactSamplesD6Chunk032_component0_neg

theorem compactSamplesD6Chunk032_component1_pos : compactSamplesD6Chunk032.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk032_component1_neg : compactSamplesD6Chunk032.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk032_component1 : compactSamplesD6Chunk032.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk032_component1_pos compactSamplesD6Chunk032_component1_neg

theorem compactSamplesD6Chunk032_component2_pos : compactSamplesD6Chunk032.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk032_component2_neg : compactSamplesD6Chunk032.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk032_component2 : compactSamplesD6Chunk032.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk032_component2_pos compactSamplesD6Chunk032_component2_neg

theorem compactSamplesD6Chunk032_component3_pos : compactSamplesD6Chunk032.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk032_component3_neg : compactSamplesD6Chunk032.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk032_component3 : compactSamplesD6Chunk032.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk032_component3_pos compactSamplesD6Chunk032_component3_neg

theorem compactSamplesD6Chunk032_checked : compactSamplesD6Chunk032.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk032_component0 compactSamplesD6Chunk032_component1 compactSamplesD6Chunk032_component2 compactSamplesD6Chunk032_component3

end Goldbach.DS6.Finite
