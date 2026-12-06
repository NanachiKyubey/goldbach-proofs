import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk229 : List (CompactSampleData 6) := [
  ⟨⟨![8804, 8972, 9202, 9964, 10256, 10402], 16⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![7728, 7840, 8186, 8397, 8819, 9430], 14⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk229_component0_pos : compactSamplesD6Chunk229.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk229_component0_neg : compactSamplesD6Chunk229.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk229_component0 : compactSamplesD6Chunk229.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk229_component0_pos compactSamplesD6Chunk229_component0_neg

theorem compactSamplesD6Chunk229_component1_pos : compactSamplesD6Chunk229.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk229_component1_neg : compactSamplesD6Chunk229.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk229_component1 : compactSamplesD6Chunk229.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk229_component1_pos compactSamplesD6Chunk229_component1_neg

theorem compactSamplesD6Chunk229_component2_pos : compactSamplesD6Chunk229.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk229_component2_neg : compactSamplesD6Chunk229.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk229_component2 : compactSamplesD6Chunk229.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk229_component2_pos compactSamplesD6Chunk229_component2_neg

theorem compactSamplesD6Chunk229_component3_pos : compactSamplesD6Chunk229.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk229_component3_neg : compactSamplesD6Chunk229.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk229_component3 : compactSamplesD6Chunk229.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk229_component3_pos compactSamplesD6Chunk229_component3_neg

theorem compactSamplesD6Chunk229_checked : compactSamplesD6Chunk229.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk229_component0 compactSamplesD6Chunk229_component1 compactSamplesD6Chunk229_component2 compactSamplesD6Chunk229_component3

def compactSamplesD6Chunk230 : List (CompactSampleData 6) := [
  ⟨⟨![6624, 6736, 6894, 7047, 7353, 8546], 12⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![3735, 3781, 4574, 4597, 4643, 7470], 8⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5053333334, 5097777760⟩, ⟨4839999996, 4800000000⟩, ⟨4807769844, 4694436526⟩⟩⟩]

theorem compactSamplesD6Chunk230_component0_pos : compactSamplesD6Chunk230.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk230_component0_neg : compactSamplesD6Chunk230.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk230_component0 : compactSamplesD6Chunk230.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk230_component0_pos compactSamplesD6Chunk230_component0_neg

theorem compactSamplesD6Chunk230_component1_pos : compactSamplesD6Chunk230.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk230_component1_neg : compactSamplesD6Chunk230.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk230_component1 : compactSamplesD6Chunk230.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk230_component1_pos compactSamplesD6Chunk230_component1_neg

theorem compactSamplesD6Chunk230_component2_pos : compactSamplesD6Chunk230.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk230_component2_neg : compactSamplesD6Chunk230.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk230_component2 : compactSamplesD6Chunk230.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk230_component2_pos compactSamplesD6Chunk230_component2_neg

theorem compactSamplesD6Chunk230_component3_pos : compactSamplesD6Chunk230.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk230_component3_neg : compactSamplesD6Chunk230.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk230_component3 : compactSamplesD6Chunk230.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk230_component3_pos compactSamplesD6Chunk230_component3_neg

theorem compactSamplesD6Chunk230_checked : compactSamplesD6Chunk230.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk230_component0 compactSamplesD6Chunk230_component1 compactSamplesD6Chunk230_component2 compactSamplesD6Chunk230_component3

end Goldbach.DS6.Finite
