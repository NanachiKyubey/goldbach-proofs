import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk227 : List (CompactSampleData 6) := [
  ⟨⟨![6982, 7156, 7494, 7647, 7953, 9568], 13⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![3270, 3382, 3702, 3730, 3744, 3772], 6⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk227_component0_pos : compactSamplesD6Chunk227.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk227_component0_neg : compactSamplesD6Chunk227.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk227_component0 : compactSamplesD6Chunk227.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk227_component0_pos compactSamplesD6Chunk227_component0_neg

theorem compactSamplesD6Chunk227_component1_pos : compactSamplesD6Chunk227.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk227_component1_neg : compactSamplesD6Chunk227.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk227_component1 : compactSamplesD6Chunk227.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk227_component1_pos compactSamplesD6Chunk227_component1_neg

theorem compactSamplesD6Chunk227_component2_pos : compactSamplesD6Chunk227.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk227_component2_neg : compactSamplesD6Chunk227.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk227_component2 : compactSamplesD6Chunk227.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk227_component2_pos compactSamplesD6Chunk227_component2_neg

theorem compactSamplesD6Chunk227_component3_pos : compactSamplesD6Chunk227.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk227_component3_neg : compactSamplesD6Chunk227.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk227_component3 : compactSamplesD6Chunk227.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk227_component3_pos compactSamplesD6Chunk227_component3_neg

theorem compactSamplesD6Chunk227_checked : compactSamplesD6Chunk227.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk227_component0 compactSamplesD6Chunk227_component1 compactSamplesD6Chunk227_component2 compactSamplesD6Chunk227_component3

def compactSamplesD6Chunk228 : List (CompactSampleData 6) := [
  ⟨⟨![5464, 5632, 5908, 5964, 6488, 6544], 10⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![6582, 6750, 6989, 7270, 7664, 7945], 12⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk228_component0_pos : compactSamplesD6Chunk228.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk228_component0_neg : compactSamplesD6Chunk228.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk228_component0 : compactSamplesD6Chunk228.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk228_component0_pos compactSamplesD6Chunk228_component0_neg

theorem compactSamplesD6Chunk228_component1_pos : compactSamplesD6Chunk228.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk228_component1_neg : compactSamplesD6Chunk228.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk228_component1 : compactSamplesD6Chunk228.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk228_component1_pos compactSamplesD6Chunk228_component1_neg

theorem compactSamplesD6Chunk228_component2_pos : compactSamplesD6Chunk228.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk228_component2_neg : compactSamplesD6Chunk228.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk228_component2 : compactSamplesD6Chunk228.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk228_component2_pos compactSamplesD6Chunk228_component2_neg

theorem compactSamplesD6Chunk228_component3_pos : compactSamplesD6Chunk228.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk228_component3_neg : compactSamplesD6Chunk228.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk228_component3 : compactSamplesD6Chunk228.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk228_component3_pos compactSamplesD6Chunk228_component3_neg

theorem compactSamplesD6Chunk228_checked : compactSamplesD6Chunk228.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk228_component0 compactSamplesD6Chunk228_component1 compactSamplesD6Chunk228_component2 compactSamplesD6Chunk228_component3

end Goldbach.DS6.Finite
