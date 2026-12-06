import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk055 : List (CompactSampleData 6) := [
  ⟨⟨![9295, 9413, 9649, 10538, 14576, 14929], 19⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![6709, 7084, 7408, 7622, 10332, 11245], 14⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

theorem compactSamplesD6Chunk055_component0_pos : compactSamplesD6Chunk055.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk055_component0_neg : compactSamplesD6Chunk055.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk055_component0 : compactSamplesD6Chunk055.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk055_component0_pos compactSamplesD6Chunk055_component0_neg

theorem compactSamplesD6Chunk055_component1_pos : compactSamplesD6Chunk055.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk055_component1_neg : compactSamplesD6Chunk055.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk055_component1 : compactSamplesD6Chunk055.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk055_component1_pos compactSamplesD6Chunk055_component1_neg

theorem compactSamplesD6Chunk055_component2_pos : compactSamplesD6Chunk055.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk055_component2_neg : compactSamplesD6Chunk055.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk055_component2 : compactSamplesD6Chunk055.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk055_component2_pos compactSamplesD6Chunk055_component2_neg

theorem compactSamplesD6Chunk055_component3_pos : compactSamplesD6Chunk055.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk055_component3_neg : compactSamplesD6Chunk055.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk055_component3 : compactSamplesD6Chunk055.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk055_component3_pos compactSamplesD6Chunk055_component3_neg

theorem compactSamplesD6Chunk055_checked : compactSamplesD6Chunk055.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk055_component0 compactSamplesD6Chunk055_component1 compactSamplesD6Chunk055_component2 compactSamplesD6Chunk055_component3

def compactSamplesD6Chunk056 : List (CompactSampleData 6) := [
  ⟨⟨![7755, 7968, 8292, 8710, 11960, 12915], 16⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![6785, 7295, 7496, 7738, 10476, 10610], 14⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

theorem compactSamplesD6Chunk056_component0_pos : compactSamplesD6Chunk056.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk056_component0_neg : compactSamplesD6Chunk056.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk056_component0 : compactSamplesD6Chunk056.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk056_component0_pos compactSamplesD6Chunk056_component0_neg

theorem compactSamplesD6Chunk056_component1_pos : compactSamplesD6Chunk056.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk056_component1_neg : compactSamplesD6Chunk056.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk056_component1 : compactSamplesD6Chunk056.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk056_component1_pos compactSamplesD6Chunk056_component1_neg

theorem compactSamplesD6Chunk056_component2_pos : compactSamplesD6Chunk056.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk056_component2_neg : compactSamplesD6Chunk056.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk056_component2 : compactSamplesD6Chunk056.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk056_component2_pos compactSamplesD6Chunk056_component2_neg

theorem compactSamplesD6Chunk056_component3_pos : compactSamplesD6Chunk056.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk056_component3_neg : compactSamplesD6Chunk056.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk056_component3 : compactSamplesD6Chunk056.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk056_component3_pos compactSamplesD6Chunk056_component3_neg

theorem compactSamplesD6Chunk056_checked : compactSamplesD6Chunk056.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk056_component0 compactSamplesD6Chunk056_component1 compactSamplesD6Chunk056_component2 compactSamplesD6Chunk056_component3

end Goldbach.DS6.Finite
