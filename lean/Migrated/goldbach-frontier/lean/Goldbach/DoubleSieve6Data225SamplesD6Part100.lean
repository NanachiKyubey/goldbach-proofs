import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk199 : List (CompactSampleData 6) := [
  ⟨⟨![6627, 7285, 8112, 8633, 8757, 10986], 14⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![5795, 6270, 6888, 7136, 7316, 9795], 12⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4760000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

theorem compactSamplesD6Chunk199_component0_pos : compactSamplesD6Chunk199.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk199_component0_neg : compactSamplesD6Chunk199.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk199_component0 : compactSamplesD6Chunk199.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk199_component0_pos compactSamplesD6Chunk199_component0_neg

theorem compactSamplesD6Chunk199_component1_pos : compactSamplesD6Chunk199.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk199_component1_neg : compactSamplesD6Chunk199.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk199_component1 : compactSamplesD6Chunk199.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk199_component1_pos compactSamplesD6Chunk199_component1_neg

theorem compactSamplesD6Chunk199_component2_pos : compactSamplesD6Chunk199.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk199_component2_neg : compactSamplesD6Chunk199.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk199_component2 : compactSamplesD6Chunk199.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk199_component2_pos compactSamplesD6Chunk199_component2_neg

theorem compactSamplesD6Chunk199_component3_pos : compactSamplesD6Chunk199.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk199_component3_neg : compactSamplesD6Chunk199.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk199_component3 : compactSamplesD6Chunk199.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk199_component3_pos compactSamplesD6Chunk199_component3_neg

theorem compactSamplesD6Chunk199_checked : compactSamplesD6Chunk199.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk199_component0 compactSamplesD6Chunk199_component1 compactSamplesD6Chunk199_component2 compactSamplesD6Chunk199_component3

def compactSamplesD6Chunk200 : List (CompactSampleData 6) := [
  ⟨⟨![2807, 3350, 3725, 3771, 3794, 4153], 6⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![2807, 3350, 3679, 3725, 3794, 4245], 6⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk200_component0_pos : compactSamplesD6Chunk200.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk200_component0_neg : compactSamplesD6Chunk200.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk200_component0 : compactSamplesD6Chunk200.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk200_component0_pos compactSamplesD6Chunk200_component0_neg

theorem compactSamplesD6Chunk200_component1_pos : compactSamplesD6Chunk200.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk200_component1_neg : compactSamplesD6Chunk200.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk200_component1 : compactSamplesD6Chunk200.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk200_component1_pos compactSamplesD6Chunk200_component1_neg

theorem compactSamplesD6Chunk200_component2_pos : compactSamplesD6Chunk200.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk200_component2_neg : compactSamplesD6Chunk200.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk200_component2 : compactSamplesD6Chunk200.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk200_component2_pos compactSamplesD6Chunk200_component2_neg

theorem compactSamplesD6Chunk200_component3_pos : compactSamplesD6Chunk200.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk200_component3_neg : compactSamplesD6Chunk200.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk200_component3 : compactSamplesD6Chunk200.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk200_component3_pos compactSamplesD6Chunk200_component3_neg

theorem compactSamplesD6Chunk200_checked : compactSamplesD6Chunk200.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk200_component0 compactSamplesD6Chunk200_component1 compactSamplesD6Chunk200_component2 compactSamplesD6Chunk200_component3

end Goldbach.DS6.Finite
