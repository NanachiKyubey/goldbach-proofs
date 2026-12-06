import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk195 : List (CompactSampleData 6) := [
  ⟨⟨![5691, 5860, 6954, 7318, 7494, 9883], 12⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4724960330⟩⟩⟩,
  ⟨⟨![6693, 7010, 8012, 8339, 8626, 11720], 14⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5142222200⟩, ⟨4839999996, 4770000000⟩, ⟨4803333334, 4735626996⟩⟩⟩]

theorem compactSamplesD6Chunk195_component0_pos : compactSamplesD6Chunk195.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk195_component0_neg : compactSamplesD6Chunk195.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk195_component0 : compactSamplesD6Chunk195.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk195_component0_pos compactSamplesD6Chunk195_component0_neg

theorem compactSamplesD6Chunk195_component1_pos : compactSamplesD6Chunk195.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk195_component1_neg : compactSamplesD6Chunk195.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk195_component1 : compactSamplesD6Chunk195.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk195_component1_pos compactSamplesD6Chunk195_component1_neg

theorem compactSamplesD6Chunk195_component2_pos : compactSamplesD6Chunk195.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk195_component2_neg : compactSamplesD6Chunk195.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk195_component2 : compactSamplesD6Chunk195.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk195_component2_pos compactSamplesD6Chunk195_component2_neg

theorem compactSamplesD6Chunk195_component3_pos : compactSamplesD6Chunk195.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk195_component3_neg : compactSamplesD6Chunk195.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk195_component3 : compactSamplesD6Chunk195.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk195_component3_pos compactSamplesD6Chunk195_component3_neg

theorem compactSamplesD6Chunk195_checked : compactSamplesD6Chunk195.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk195_component0 compactSamplesD6Chunk195_component1 compactSamplesD6Chunk195_component2 compactSamplesD6Chunk195_component3

def compactSamplesD6Chunk196 : List (CompactSampleData 6) := [
  ⟨⟨![2878, 2978, 3592, 3622, 3706, 4824], 6⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4750000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![4882, 5130, 5782, 5849, 6044, 8313], 10⟩, ⟨⟨4870000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4750000000⟩, ⟨4803333334, 4730666680⟩⟩⟩]

theorem compactSamplesD6Chunk196_component0_pos : compactSamplesD6Chunk196.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk196_component0_neg : compactSamplesD6Chunk196.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk196_component0 : compactSamplesD6Chunk196.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk196_component0_pos compactSamplesD6Chunk196_component0_neg

theorem compactSamplesD6Chunk196_component1_pos : compactSamplesD6Chunk196.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk196_component1_neg : compactSamplesD6Chunk196.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk196_component1 : compactSamplesD6Chunk196.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk196_component1_pos compactSamplesD6Chunk196_component1_neg

theorem compactSamplesD6Chunk196_component2_pos : compactSamplesD6Chunk196.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk196_component2_neg : compactSamplesD6Chunk196.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk196_component2 : compactSamplesD6Chunk196.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk196_component2_pos compactSamplesD6Chunk196_component2_neg

theorem compactSamplesD6Chunk196_component3_pos : compactSamplesD6Chunk196.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk196_component3_neg : compactSamplesD6Chunk196.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk196_component3 : compactSamplesD6Chunk196.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk196_component3_pos compactSamplesD6Chunk196_component3_neg

theorem compactSamplesD6Chunk196_checked : compactSamplesD6Chunk196.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk196_component0 compactSamplesD6Chunk196_component1 compactSamplesD6Chunk196_component2 compactSamplesD6Chunk196_component3

end Goldbach.DS6.Finite
