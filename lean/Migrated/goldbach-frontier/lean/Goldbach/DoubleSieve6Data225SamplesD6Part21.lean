import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk041 : List (CompactSampleData 6) := [
  ⟨⟨![3740, 4346, 4360, 4388, 4514, 7452], 8⟩, ⟨⟨11780000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11804444524⟩⟩⟩,
  ⟨⟨![10075, 10193, 10406, 10568, 11292, 23066], 21⟩, ⟨⟨12020000000, 12020000000⟩, ⟨12564444440, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11704444510⟩⟩⟩]

theorem compactSamplesD6Chunk041_component0_pos : compactSamplesD6Chunk041.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk041_component0_neg : compactSamplesD6Chunk041.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk041_component0 : compactSamplesD6Chunk041.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk041_component0_pos compactSamplesD6Chunk041_component0_neg

theorem compactSamplesD6Chunk041_component1_pos : compactSamplesD6Chunk041.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk041_component1_neg : compactSamplesD6Chunk041.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk041_component1 : compactSamplesD6Chunk041.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk041_component1_pos compactSamplesD6Chunk041_component1_neg

theorem compactSamplesD6Chunk041_component2_pos : compactSamplesD6Chunk041.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk041_component2_neg : compactSamplesD6Chunk041.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk041_component2 : compactSamplesD6Chunk041.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk041_component2_pos compactSamplesD6Chunk041_component2_neg

theorem compactSamplesD6Chunk041_component3_pos : compactSamplesD6Chunk041.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk041_component3_neg : compactSamplesD6Chunk041.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk041_component3 : compactSamplesD6Chunk041.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk041_component3_pos compactSamplesD6Chunk041_component3_neg

theorem compactSamplesD6Chunk041_checked : compactSamplesD6Chunk041.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk041_component0 compactSamplesD6Chunk041_component1 compactSamplesD6Chunk041_component2 compactSamplesD6Chunk041_component3

def compactSamplesD6Chunk042 : List (CompactSampleData 6) := [
  ⟨⟨![9029, 9147, 9360, 9522, 10116, 21226], 19⟩, ⟨⟨11970000000, 11970000000⟩, ⟨12542222210, 12506666626⟩, ⟨12000000000, 12000000000⟩, ⟨12004444444, 11715555620⟩⟩⟩,
  ⟨⟨![5734, 5780, 5803, 5849, 6272, 10162], 11⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9360000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk042_component0_pos : compactSamplesD6Chunk042.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk042_component0_neg : compactSamplesD6Chunk042.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk042_component0 : compactSamplesD6Chunk042.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk042_component0_pos compactSamplesD6Chunk042_component0_neg

theorem compactSamplesD6Chunk042_component1_pos : compactSamplesD6Chunk042.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk042_component1_neg : compactSamplesD6Chunk042.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk042_component1 : compactSamplesD6Chunk042.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk042_component1_pos compactSamplesD6Chunk042_component1_neg

theorem compactSamplesD6Chunk042_component2_pos : compactSamplesD6Chunk042.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk042_component2_neg : compactSamplesD6Chunk042.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk042_component2 : compactSamplesD6Chunk042.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk042_component2_pos compactSamplesD6Chunk042_component2_neg

theorem compactSamplesD6Chunk042_component3_pos : compactSamplesD6Chunk042.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk042_component3_neg : compactSamplesD6Chunk042.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk042_component3 : compactSamplesD6Chunk042.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk042_component3_pos compactSamplesD6Chunk042_component3_neg

theorem compactSamplesD6Chunk042_checked : compactSamplesD6Chunk042.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk042_component0 compactSamplesD6Chunk042_component1 compactSamplesD6Chunk042_component2 compactSamplesD6Chunk042_component3

end Goldbach.DS6.Finite
