import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk073 : List (CompactSampleData 6) := [
  ⟨⟨![6075, 6385, 6582, 6750, 8549, 8859], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5216, 5272, 5464, 5632, 7180, 7236], 10⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk073_component0_pos : compactSamplesD6Chunk073.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk073_component0_neg : compactSamplesD6Chunk073.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk073_component0 : compactSamplesD6Chunk073.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk073_component0_pos compactSamplesD6Chunk073_component0_neg

theorem compactSamplesD6Chunk073_component1_pos : compactSamplesD6Chunk073.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk073_component1_neg : compactSamplesD6Chunk073.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk073_component1 : compactSamplesD6Chunk073.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk073_component1_pos compactSamplesD6Chunk073_component1_neg

theorem compactSamplesD6Chunk073_component2_pos : compactSamplesD6Chunk073.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk073_component2_neg : compactSamplesD6Chunk073.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk073_component2 : compactSamplesD6Chunk073.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk073_component2_pos compactSamplesD6Chunk073_component2_neg

theorem compactSamplesD6Chunk073_component3_pos : compactSamplesD6Chunk073.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk073_component3_neg : compactSamplesD6Chunk073.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk073_component3 : compactSamplesD6Chunk073.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk073_component3_pos compactSamplesD6Chunk073_component3_neg

theorem compactSamplesD6Chunk073_checked : compactSamplesD6Chunk073.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk073_component0 compactSamplesD6Chunk073_component1 compactSamplesD6Chunk073_component2 compactSamplesD6Chunk073_component3

def compactSamplesD6Chunk074 : List (CompactSampleData 6) := [
  ⟨⟨![7098, 7380, 7756, 7868, 9764, 10534], 14⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![10220, 10650, 11040, 11208, 12690, 16192], 20⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk074_component0_pos : compactSamplesD6Chunk074.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk074_component0_neg : compactSamplesD6Chunk074.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk074_component0 : compactSamplesD6Chunk074.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk074_component0_pos compactSamplesD6Chunk074_component0_neg

theorem compactSamplesD6Chunk074_component1_pos : compactSamplesD6Chunk074.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk074_component1_neg : compactSamplesD6Chunk074.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk074_component1 : compactSamplesD6Chunk074.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk074_component1_pos compactSamplesD6Chunk074_component1_neg

theorem compactSamplesD6Chunk074_component2_pos : compactSamplesD6Chunk074.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk074_component2_neg : compactSamplesD6Chunk074.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk074_component2 : compactSamplesD6Chunk074.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk074_component2_pos compactSamplesD6Chunk074_component2_neg

theorem compactSamplesD6Chunk074_component3_pos : compactSamplesD6Chunk074.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk074_component3_neg : compactSamplesD6Chunk074.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk074_component3 : compactSamplesD6Chunk074.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk074_component3_pos compactSamplesD6Chunk074_component3_neg

theorem compactSamplesD6Chunk074_checked : compactSamplesD6Chunk074.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk074_component0 compactSamplesD6Chunk074_component1 compactSamplesD6Chunk074_component2 compactSamplesD6Chunk074_component3

end Goldbach.DS6.Finite
