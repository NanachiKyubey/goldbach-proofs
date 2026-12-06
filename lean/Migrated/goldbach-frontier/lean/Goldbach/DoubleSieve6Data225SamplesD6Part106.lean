import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk211 : List (CompactSampleData 6) := [
  ⟨⟨![5289, 5474, 6300, 6744, 7841, 7952], 11⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![8508, 9112, 10382, 11046, 11681, 14071], 18⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4724960330⟩⟩⟩]

theorem compactSamplesD6Chunk211_component0_pos : compactSamplesD6Chunk211.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk211_component0_neg : compactSamplesD6Chunk211.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk211_component0 : compactSamplesD6Chunk211.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk211_component0_pos compactSamplesD6Chunk211_component0_neg

theorem compactSamplesD6Chunk211_component1_pos : compactSamplesD6Chunk211.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk211_component1_neg : compactSamplesD6Chunk211.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk211_component1 : compactSamplesD6Chunk211.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk211_component1_pos compactSamplesD6Chunk211_component1_neg

theorem compactSamplesD6Chunk211_component2_pos : compactSamplesD6Chunk211.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk211_component2_neg : compactSamplesD6Chunk211.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk211_component2 : compactSamplesD6Chunk211.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk211_component2_pos compactSamplesD6Chunk211_component2_neg

theorem compactSamplesD6Chunk211_component3_pos : compactSamplesD6Chunk211.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk211_component3_neg : compactSamplesD6Chunk211.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk211_component3 : compactSamplesD6Chunk211.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk211_component3_pos compactSamplesD6Chunk211_component3_neg

theorem compactSamplesD6Chunk211_checked : compactSamplesD6Chunk211.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk211_component0 compactSamplesD6Chunk211_component1 compactSamplesD6Chunk211_component2 compactSamplesD6Chunk211_component3

def compactSamplesD6Chunk212 : List (CompactSampleData 6) := [
  ⟨⟨![4790, 5146, 5688, 5950, 6306, 8120], 10⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4790000000⟩, ⟨4803333334, 4735626996⟩⟩⟩,
  ⟨⟨![3860, 4156, 4602, 4750, 5679, 5753], 8⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk212_component0_pos : compactSamplesD6Chunk212.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk212_component0_neg : compactSamplesD6Chunk212.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk212_component0 : compactSamplesD6Chunk212.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk212_component0_pos compactSamplesD6Chunk212_component0_neg

theorem compactSamplesD6Chunk212_component1_pos : compactSamplesD6Chunk212.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk212_component1_neg : compactSamplesD6Chunk212.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk212_component1 : compactSamplesD6Chunk212.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk212_component1_pos compactSamplesD6Chunk212_component1_neg

theorem compactSamplesD6Chunk212_component2_pos : compactSamplesD6Chunk212.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk212_component2_neg : compactSamplesD6Chunk212.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk212_component2 : compactSamplesD6Chunk212.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk212_component2_pos compactSamplesD6Chunk212_component2_neg

theorem compactSamplesD6Chunk212_component3_pos : compactSamplesD6Chunk212.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk212_component3_neg : compactSamplesD6Chunk212.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk212_component3 : compactSamplesD6Chunk212.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk212_component3_pos compactSamplesD6Chunk212_component3_neg

theorem compactSamplesD6Chunk212_checked : compactSamplesD6Chunk212.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk212_component0 compactSamplesD6Chunk212_component1 compactSamplesD6Chunk212_component2 compactSamplesD6Chunk212_component3

end Goldbach.DS6.Finite
