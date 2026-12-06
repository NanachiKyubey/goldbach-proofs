import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk221 : List (CompactSampleData 6) := [
  ⟨⟨![5089, 5168, 5708, 6016, 6146, 7873], 10⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![8105, 9456, 10497, 10887, 11027, 11228], 17⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk221_component0_pos : compactSamplesD6Chunk221.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk221_component0_neg : compactSamplesD6Chunk221.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk221_component0 : compactSamplesD6Chunk221.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk221_component0_pos compactSamplesD6Chunk221_component0_neg

theorem compactSamplesD6Chunk221_component1_pos : compactSamplesD6Chunk221.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk221_component1_neg : compactSamplesD6Chunk221.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk221_component1 : compactSamplesD6Chunk221.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk221_component1_pos compactSamplesD6Chunk221_component1_neg

theorem compactSamplesD6Chunk221_component2_pos : compactSamplesD6Chunk221.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk221_component2_neg : compactSamplesD6Chunk221.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk221_component2 : compactSamplesD6Chunk221.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk221_component2_pos compactSamplesD6Chunk221_component2_neg

theorem compactSamplesD6Chunk221_component3_pos : compactSamplesD6Chunk221.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk221_component3_neg : compactSamplesD6Chunk221.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk221_component3 : compactSamplesD6Chunk221.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk221_component3_pos compactSamplesD6Chunk221_component3_neg

theorem compactSamplesD6Chunk221_checked : compactSamplesD6Chunk221.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk221_component0 compactSamplesD6Chunk221_component1 compactSamplesD6Chunk221_component2 compactSamplesD6Chunk221_component3

def compactSamplesD6Chunk222 : List (CompactSampleData 6) := [
  ⟨⟨![9793, 10996, 11899, 12529, 13268, 13515], 20⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![11783, 13046, 14051, 15192, 15638, 16690], 24⟩, ⟨⟨4830000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk222_component0_pos : compactSamplesD6Chunk222.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk222_component0_neg : compactSamplesD6Chunk222.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk222_component0 : compactSamplesD6Chunk222.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk222_component0_pos compactSamplesD6Chunk222_component0_neg

theorem compactSamplesD6Chunk222_component1_pos : compactSamplesD6Chunk222.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk222_component1_neg : compactSamplesD6Chunk222.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk222_component1 : compactSamplesD6Chunk222.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk222_component1_pos compactSamplesD6Chunk222_component1_neg

theorem compactSamplesD6Chunk222_component2_pos : compactSamplesD6Chunk222.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk222_component2_neg : compactSamplesD6Chunk222.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk222_component2 : compactSamplesD6Chunk222.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk222_component2_pos compactSamplesD6Chunk222_component2_neg

theorem compactSamplesD6Chunk222_component3_pos : compactSamplesD6Chunk222.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk222_component3_neg : compactSamplesD6Chunk222.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk222_component3 : compactSamplesD6Chunk222.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk222_component3_pos compactSamplesD6Chunk222_component3_neg

theorem compactSamplesD6Chunk222_checked : compactSamplesD6Chunk222.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk222_component0 compactSamplesD6Chunk222_component1 compactSamplesD6Chunk222_component2 compactSamplesD6Chunk222_component3

end Goldbach.DS6.Finite
