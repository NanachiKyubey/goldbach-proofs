import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk039 : List (CompactSampleData 6) := [
  ⟨⟨![4902, 5202, 5436, 5492, 5632, 9336], 10⟩, ⟨⟨11810000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11815555636⟩⟩⟩,
  ⟨⟨![2798, 2826, 3256, 3284, 3382, 6054], 6⟩, ⟨⟨11840000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11777777854⟩⟩⟩]

theorem compactSamplesD6Chunk039_component0_pos : compactSamplesD6Chunk039.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk039_component0_neg : compactSamplesD6Chunk039.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk039_component0 : compactSamplesD6Chunk039.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk039_component0_pos compactSamplesD6Chunk039_component0_neg

theorem compactSamplesD6Chunk039_component1_pos : compactSamplesD6Chunk039.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk039_component1_neg : compactSamplesD6Chunk039.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk039_component1 : compactSamplesD6Chunk039.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk039_component1_pos compactSamplesD6Chunk039_component1_neg

theorem compactSamplesD6Chunk039_component2_pos : compactSamplesD6Chunk039.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk039_component2_neg : compactSamplesD6Chunk039.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk039_component2 : compactSamplesD6Chunk039.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk039_component2_pos compactSamplesD6Chunk039_component2_neg

theorem compactSamplesD6Chunk039_component3_pos : compactSamplesD6Chunk039.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk039_component3_neg : compactSamplesD6Chunk039.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk039_component3 : compactSamplesD6Chunk039.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk039_component3_pos compactSamplesD6Chunk039_component3_neg

theorem compactSamplesD6Chunk039_checked : compactSamplesD6Chunk039.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk039_component0 compactSamplesD6Chunk039_component1 compactSamplesD6Chunk039_component2 compactSamplesD6Chunk039_component3

def compactSamplesD6Chunk040 : List (CompactSampleData 6) := [
  ⟨⟨![5709, 5991, 6624, 6708, 6750, 11418], 12⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11804444524⟩⟩⟩,
  ⟨⟨![8470, 8801, 9014, 9176, 9798, 19541], 18⟩, ⟨⟨11990000000, 11990000000⟩, ⟨12528888884, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11708888956⟩⟩⟩]

theorem compactSamplesD6Chunk040_component0_pos : compactSamplesD6Chunk040.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk040_component0_neg : compactSamplesD6Chunk040.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk040_component0 : compactSamplesD6Chunk040.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk040_component0_pos compactSamplesD6Chunk040_component0_neg

theorem compactSamplesD6Chunk040_component1_pos : compactSamplesD6Chunk040.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk040_component1_neg : compactSamplesD6Chunk040.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk040_component1 : compactSamplesD6Chunk040.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk040_component1_pos compactSamplesD6Chunk040_component1_neg

theorem compactSamplesD6Chunk040_component2_pos : compactSamplesD6Chunk040.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk040_component2_neg : compactSamplesD6Chunk040.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk040_component2 : compactSamplesD6Chunk040.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk040_component2_pos compactSamplesD6Chunk040_component2_neg

theorem compactSamplesD6Chunk040_component3_pos : compactSamplesD6Chunk040.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk040_component3_neg : compactSamplesD6Chunk040.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk040_component3 : compactSamplesD6Chunk040.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk040_component3_pos compactSamplesD6Chunk040_component3_neg

theorem compactSamplesD6Chunk040_checked : compactSamplesD6Chunk040.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk040_component0 compactSamplesD6Chunk040_component1 compactSamplesD6Chunk040_component2 compactSamplesD6Chunk040_component3

end Goldbach.DS6.Finite
