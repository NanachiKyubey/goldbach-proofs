import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk057 : List (CompactSampleData 6) := [
  ⟨⟨![7787, 8209, 8521, 8884, 11921, 12278], 16⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![8362, 8548, 8971, 9464, 12867, 12988], 17⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

theorem compactSamplesD6Chunk057_component0_pos : compactSamplesD6Chunk057.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk057_component0_neg : compactSamplesD6Chunk057.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk057_component0 : compactSamplesD6Chunk057.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk057_component0_pos compactSamplesD6Chunk057_component0_neg

theorem compactSamplesD6Chunk057_component1_pos : compactSamplesD6Chunk057.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk057_component1_neg : compactSamplesD6Chunk057.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk057_component1 : compactSamplesD6Chunk057.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk057_component1_pos compactSamplesD6Chunk057_component1_neg

theorem compactSamplesD6Chunk057_component2_pos : compactSamplesD6Chunk057.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk057_component2_neg : compactSamplesD6Chunk057.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk057_component2 : compactSamplesD6Chunk057.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk057_component2_pos compactSamplesD6Chunk057_component2_neg

theorem compactSamplesD6Chunk057_component3_pos : compactSamplesD6Chunk057.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk057_component3_neg : compactSamplesD6Chunk057.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk057_component3 : compactSamplesD6Chunk057.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk057_component3_pos compactSamplesD6Chunk057_component3_neg

theorem compactSamplesD6Chunk057_checked : compactSamplesD6Chunk057.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk057_component0 compactSamplesD6Chunk057_component1 compactSamplesD6Chunk057_component2 compactSamplesD6Chunk057_component3

def compactSamplesD6Chunk058 : List (CompactSampleData 6) := [
  ⟨⟨![6871, 7033, 7519, 7724, 10200, 11053], 14⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![11562, 12312, 12636, 13008, 16245, 20637], 24⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

theorem compactSamplesD6Chunk058_component0_pos : compactSamplesD6Chunk058.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk058_component0_neg : compactSamplesD6Chunk058.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk058_component0 : compactSamplesD6Chunk058.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk058_component0_pos compactSamplesD6Chunk058_component0_neg

theorem compactSamplesD6Chunk058_component1_pos : compactSamplesD6Chunk058.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk058_component1_neg : compactSamplesD6Chunk058.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk058_component1 : compactSamplesD6Chunk058.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk058_component1_pos compactSamplesD6Chunk058_component1_neg

theorem compactSamplesD6Chunk058_component2_pos : compactSamplesD6Chunk058.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk058_component2_neg : compactSamplesD6Chunk058.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk058_component2 : compactSamplesD6Chunk058.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk058_component2_pos compactSamplesD6Chunk058_component2_neg

theorem compactSamplesD6Chunk058_component3_pos : compactSamplesD6Chunk058.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk058_component3_neg : compactSamplesD6Chunk058.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk058_component3 : compactSamplesD6Chunk058.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk058_component3_pos compactSamplesD6Chunk058_component3_neg

theorem compactSamplesD6Chunk058_checked : compactSamplesD6Chunk058.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk058_component0 compactSamplesD6Chunk058_component1 compactSamplesD6Chunk058_component2 compactSamplesD6Chunk058_component3

end Goldbach.DS6.Finite
