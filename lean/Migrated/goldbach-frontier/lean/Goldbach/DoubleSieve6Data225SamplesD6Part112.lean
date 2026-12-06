import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk223 : List (CompactSampleData 6) := [
  ⟨⟨![12488, 13286, 14668, 16256, 16572, 16730], 25⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![8490, 8994, 10055, 10473, 10863, 12325], 17⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk223_component0_pos : compactSamplesD6Chunk223.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk223_component0_neg : compactSamplesD6Chunk223.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk223_component0 : compactSamplesD6Chunk223.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk223_component0_pos compactSamplesD6Chunk223_component0_neg

theorem compactSamplesD6Chunk223_component1_pos : compactSamplesD6Chunk223.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk223_component1_neg : compactSamplesD6Chunk223.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk223_component1 : compactSamplesD6Chunk223.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk223_component1_pos compactSamplesD6Chunk223_component1_neg

theorem compactSamplesD6Chunk223_component2_pos : compactSamplesD6Chunk223.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk223_component2_neg : compactSamplesD6Chunk223.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk223_component2 : compactSamplesD6Chunk223.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk223_component2_pos compactSamplesD6Chunk223_component2_neg

theorem compactSamplesD6Chunk223_component3_pos : compactSamplesD6Chunk223.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk223_component3_neg : compactSamplesD6Chunk223.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk223_component3 : compactSamplesD6Chunk223.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk223_component3_pos compactSamplesD6Chunk223_component3_neg

theorem compactSamplesD6Chunk223_checked : compactSamplesD6Chunk223.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk223_component0 compactSamplesD6Chunk223_component1 compactSamplesD6Chunk223_component2 compactSamplesD6Chunk223_component3

def compactSamplesD6Chunk224 : List (CompactSampleData 6) := [
  ⟨⟨![5210, 5486, 5728, 5932, 6136, 7508], 10⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![10809, 12170, 13781, 14005, 14131, 14304], 22⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk224_component0_pos : compactSamplesD6Chunk224.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk224_component0_neg : compactSamplesD6Chunk224.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk224_component0 : compactSamplesD6Chunk224.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk224_component0_pos compactSamplesD6Chunk224_component0_neg

theorem compactSamplesD6Chunk224_component1_pos : compactSamplesD6Chunk224.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk224_component1_neg : compactSamplesD6Chunk224.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk224_component1 : compactSamplesD6Chunk224.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk224_component1_pos compactSamplesD6Chunk224_component1_neg

theorem compactSamplesD6Chunk224_component2_pos : compactSamplesD6Chunk224.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk224_component2_neg : compactSamplesD6Chunk224.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk224_component2 : compactSamplesD6Chunk224.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk224_component2_pos compactSamplesD6Chunk224_component2_neg

theorem compactSamplesD6Chunk224_component3_pos : compactSamplesD6Chunk224.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk224_component3_neg : compactSamplesD6Chunk224.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk224_component3 : compactSamplesD6Chunk224.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk224_component3_pos compactSamplesD6Chunk224_component3_neg

theorem compactSamplesD6Chunk224_checked : compactSamplesD6Chunk224.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk224_component0 compactSamplesD6Chunk224_component1 compactSamplesD6Chunk224_component2 compactSamplesD6Chunk224_component3

end Goldbach.DS6.Finite
