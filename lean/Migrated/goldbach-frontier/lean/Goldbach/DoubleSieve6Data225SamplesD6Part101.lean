import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk201 : List (CompactSampleData 6) := [
  ⟨⟨![6551, 7720, 8174, 8740, 8850, 10365], 14⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![9902, 11358, 12346, 12848, 13124, 16022], 21⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk201_component0_pos : compactSamplesD6Chunk201.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk201_component0_neg : compactSamplesD6Chunk201.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk201_component0 : compactSamplesD6Chunk201.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk201_component0_pos compactSamplesD6Chunk201_component0_neg

theorem compactSamplesD6Chunk201_component1_pos : compactSamplesD6Chunk201.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk201_component1_neg : compactSamplesD6Chunk201.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk201_component1 : compactSamplesD6Chunk201.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk201_component1_pos compactSamplesD6Chunk201_component1_neg

theorem compactSamplesD6Chunk201_component2_pos : compactSamplesD6Chunk201.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk201_component2_neg : compactSamplesD6Chunk201.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk201_component2 : compactSamplesD6Chunk201.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk201_component2_pos compactSamplesD6Chunk201_component2_neg

theorem compactSamplesD6Chunk201_component3_pos : compactSamplesD6Chunk201.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk201_component3_neg : compactSamplesD6Chunk201.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk201_component3 : compactSamplesD6Chunk201.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk201_component3_pos compactSamplesD6Chunk201_component3_neg

theorem compactSamplesD6Chunk201_checked : compactSamplesD6Chunk201.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk201_component0 compactSamplesD6Chunk201_component1 compactSamplesD6Chunk201_component2 compactSamplesD6Chunk201_component3

def compactSamplesD6Chunk202 : List (CompactSampleData 6) := [
  ⟨⟨![8626, 9854, 10352, 10612, 10972, 14384], 18⟩, ⟨⟨4850000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4770000000⟩, ⟨4803333334, 4730666680⟩⟩⟩,
  ⟨⟨![2821, 3006, 3470, 3507, 4361, 4435], 6⟩, ⟨⟨4860000000, 5020000000⟩, ⟨5075555560, 5137777756⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4729920646⟩⟩⟩]

theorem compactSamplesD6Chunk202_component0_pos : compactSamplesD6Chunk202.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk202_component0_neg : compactSamplesD6Chunk202.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk202_component0 : compactSamplesD6Chunk202.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk202_component0_pos compactSamplesD6Chunk202_component0_neg

theorem compactSamplesD6Chunk202_component1_pos : compactSamplesD6Chunk202.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk202_component1_neg : compactSamplesD6Chunk202.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk202_component1 : compactSamplesD6Chunk202.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk202_component1_pos compactSamplesD6Chunk202_component1_neg

theorem compactSamplesD6Chunk202_component2_pos : compactSamplesD6Chunk202.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk202_component2_neg : compactSamplesD6Chunk202.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk202_component2 : compactSamplesD6Chunk202.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk202_component2_pos compactSamplesD6Chunk202_component2_neg

theorem compactSamplesD6Chunk202_component3_pos : compactSamplesD6Chunk202.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk202_component3_neg : compactSamplesD6Chunk202.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk202_component3 : compactSamplesD6Chunk202.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk202_component3_pos compactSamplesD6Chunk202_component3_neg

theorem compactSamplesD6Chunk202_checked : compactSamplesD6Chunk202.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk202_component0 compactSamplesD6Chunk202_component1 compactSamplesD6Chunk202_component2 compactSamplesD6Chunk202_component3

end Goldbach.DS6.Finite
