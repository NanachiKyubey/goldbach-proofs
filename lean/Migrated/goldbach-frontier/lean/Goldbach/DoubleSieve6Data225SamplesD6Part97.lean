import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk193 : List (CompactSampleData 6) := [
  ⟨⟨![2898, 2938, 3612, 3642, 3666, 4844], 6⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4740000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![4939, 5053, 5802, 5869, 5930, 8407], 10⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4740000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

theorem compactSamplesD6Chunk193_component0_pos : compactSamplesD6Chunk193.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk193_component0_neg : compactSamplesD6Chunk193.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk193_component0 : compactSamplesD6Chunk193.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk193_component0_pos compactSamplesD6Chunk193_component0_neg

theorem compactSamplesD6Chunk193_component1_pos : compactSamplesD6Chunk193.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk193_component1_neg : compactSamplesD6Chunk193.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk193_component1 : compactSamplesD6Chunk193.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk193_component1_pos compactSamplesD6Chunk193_component1_neg

theorem compactSamplesD6Chunk193_component2_pos : compactSamplesD6Chunk193.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk193_component2_neg : compactSamplesD6Chunk193.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk193_component2 : compactSamplesD6Chunk193.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk193_component2_pos compactSamplesD6Chunk193_component2_neg

theorem compactSamplesD6Chunk193_component3_pos : compactSamplesD6Chunk193.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk193_component3_neg : compactSamplesD6Chunk193.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk193_component3 : compactSamplesD6Chunk193.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk193_component3_pos compactSamplesD6Chunk193_component3_neg

theorem compactSamplesD6Chunk193_checked : compactSamplesD6Chunk193.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk193_component0 compactSamplesD6Chunk193_component1 compactSamplesD6Chunk193_component2 compactSamplesD6Chunk193_component3

def compactSamplesD6Chunk194 : List (CompactSampleData 6) := [
  ⟨⟨![5638, 5807, 6954, 7265, 7547, 9989], 12⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4790000000⟩, ⟨4800000000, 4729920646⟩⟩⟩,
  ⟨⟨![6603, 6920, 8012, 8249, 8716, 11900], 14⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4790000000⟩, ⟨4803333334, 4740587312⟩⟩⟩]

theorem compactSamplesD6Chunk194_component0_pos : compactSamplesD6Chunk194.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk194_component0_neg : compactSamplesD6Chunk194.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk194_component0 : compactSamplesD6Chunk194.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk194_component0_pos compactSamplesD6Chunk194_component0_neg

theorem compactSamplesD6Chunk194_component1_pos : compactSamplesD6Chunk194.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk194_component1_neg : compactSamplesD6Chunk194.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk194_component1 : compactSamplesD6Chunk194.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk194_component1_pos compactSamplesD6Chunk194_component1_neg

theorem compactSamplesD6Chunk194_component2_pos : compactSamplesD6Chunk194.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk194_component2_neg : compactSamplesD6Chunk194.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk194_component2 : compactSamplesD6Chunk194.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk194_component2_pos compactSamplesD6Chunk194_component2_neg

theorem compactSamplesD6Chunk194_component3_pos : compactSamplesD6Chunk194.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk194_component3_neg : compactSamplesD6Chunk194.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk194_component3 : compactSamplesD6Chunk194.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk194_component3_pos compactSamplesD6Chunk194_component3_neg

theorem compactSamplesD6Chunk194_checked : compactSamplesD6Chunk194.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk194_component0 compactSamplesD6Chunk194_component1 compactSamplesD6Chunk194_component2 compactSamplesD6Chunk194_component3

end Goldbach.DS6.Finite
