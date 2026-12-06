import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk225 : List (CompactSampleData 6) := [
  ⟨⟨![10191, 10894, 12142, 12384, 13099, 13290], 20⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![10307, 10796, 11989, 12498, 12976, 13434], 20⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk225_component0_pos : compactSamplesD6Chunk225.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk225_component0_neg : compactSamplesD6Chunk225.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk225_component0 : compactSamplesD6Chunk225.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk225_component0_pos compactSamplesD6Chunk225_component0_neg

theorem compactSamplesD6Chunk225_component1_pos : compactSamplesD6Chunk225.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk225_component1_neg : compactSamplesD6Chunk225.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk225_component1 : compactSamplesD6Chunk225.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk225_component1_pos compactSamplesD6Chunk225_component1_neg

theorem compactSamplesD6Chunk225_component2_pos : compactSamplesD6Chunk225.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk225_component2_neg : compactSamplesD6Chunk225.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk225_component2 : compactSamplesD6Chunk225.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk225_component2_pos compactSamplesD6Chunk225_component2_neg

theorem compactSamplesD6Chunk225_component3_pos : compactSamplesD6Chunk225.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk225_component3_neg : compactSamplesD6Chunk225.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk225_component3 : compactSamplesD6Chunk225.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk225_component3_pos compactSamplesD6Chunk225_component3_neg

theorem compactSamplesD6Chunk225_checked : compactSamplesD6Chunk225.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk225_component0 compactSamplesD6Chunk225_component1 compactSamplesD6Chunk225_component2 compactSamplesD6Chunk225_component3

def compactSamplesD6Chunk226 : List (CompactSampleData 6) := [
  ⟨⟨![14018, 14372, 15997, 17291, 17667, 17855], 27⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![11431, 11740, 13146, 13450, 14058, 15375], 22⟩, ⟨⟨4820000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk226_component0_pos : compactSamplesD6Chunk226.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk226_component0_neg : compactSamplesD6Chunk226.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk226_component0 : compactSamplesD6Chunk226.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk226_component0_pos compactSamplesD6Chunk226_component0_neg

theorem compactSamplesD6Chunk226_component1_pos : compactSamplesD6Chunk226.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk226_component1_neg : compactSamplesD6Chunk226.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk226_component1 : compactSamplesD6Chunk226.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk226_component1_pos compactSamplesD6Chunk226_component1_neg

theorem compactSamplesD6Chunk226_component2_pos : compactSamplesD6Chunk226.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk226_component2_neg : compactSamplesD6Chunk226.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk226_component2 : compactSamplesD6Chunk226.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk226_component2_pos compactSamplesD6Chunk226_component2_neg

theorem compactSamplesD6Chunk226_component3_pos : compactSamplesD6Chunk226.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk226_component3_neg : compactSamplesD6Chunk226.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk226_component3 : compactSamplesD6Chunk226.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk226_component3_pos compactSamplesD6Chunk226_component3_neg

theorem compactSamplesD6Chunk226_checked : compactSamplesD6Chunk226.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk226_component0 compactSamplesD6Chunk226_component1 compactSamplesD6Chunk226_component2 compactSamplesD6Chunk226_component3

end Goldbach.DS6.Finite
