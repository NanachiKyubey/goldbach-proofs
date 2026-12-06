import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk077 : List (CompactSampleData 6) := [
  ⟨⟨![5906, 6540, 6624, 6750, 8563, 8817], 12⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![6054, 6540, 6596, 6764, 8380, 8866], 12⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk077_component0_pos : compactSamplesD6Chunk077.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk077_component0_neg : compactSamplesD6Chunk077.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk077_component0 : compactSamplesD6Chunk077.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk077_component0_pos compactSamplesD6Chunk077_component0_neg

theorem compactSamplesD6Chunk077_component1_pos : compactSamplesD6Chunk077.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk077_component1_neg : compactSamplesD6Chunk077.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk077_component1 : compactSamplesD6Chunk077.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk077_component1_pos compactSamplesD6Chunk077_component1_neg

theorem compactSamplesD6Chunk077_component2_pos : compactSamplesD6Chunk077.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk077_component2_neg : compactSamplesD6Chunk077.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk077_component2 : compactSamplesD6Chunk077.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk077_component2_pos compactSamplesD6Chunk077_component2_neg

theorem compactSamplesD6Chunk077_component3_pos : compactSamplesD6Chunk077.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk077_component3_neg : compactSamplesD6Chunk077.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk077_component3 : compactSamplesD6Chunk077.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk077_component3_pos compactSamplesD6Chunk077_component3_neg

theorem compactSamplesD6Chunk077_checked : compactSamplesD6Chunk077.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk077_component0 compactSamplesD6Chunk077_component1 compactSamplesD6Chunk077_component2 compactSamplesD6Chunk077_component3

def compactSamplesD6Chunk078 : List (CompactSampleData 6) := [
  ⟨⟨![3214, 3256, 3284, 3382, 4218, 4246], 6⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5052, 5436, 5548, 5632, 6876, 7456], 10⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk078_component0_pos : compactSamplesD6Chunk078.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk078_component0_neg : compactSamplesD6Chunk078.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk078_component0 : compactSamplesD6Chunk078.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk078_component0_pos compactSamplesD6Chunk078_component0_neg

theorem compactSamplesD6Chunk078_component1_pos : compactSamplesD6Chunk078.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk078_component1_neg : compactSamplesD6Chunk078.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk078_component1 : compactSamplesD6Chunk078.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk078_component1_pos compactSamplesD6Chunk078_component1_neg

theorem compactSamplesD6Chunk078_component2_pos : compactSamplesD6Chunk078.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk078_component2_neg : compactSamplesD6Chunk078.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk078_component2 : compactSamplesD6Chunk078.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk078_component2_pos compactSamplesD6Chunk078_component2_neg

theorem compactSamplesD6Chunk078_component3_pos : compactSamplesD6Chunk078.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk078_component3_neg : compactSamplesD6Chunk078.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk078_component3 : compactSamplesD6Chunk078.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk078_component3_pos compactSamplesD6Chunk078_component3_neg

theorem compactSamplesD6Chunk078_checked : compactSamplesD6Chunk078.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk078_component0 compactSamplesD6Chunk078_component1 compactSamplesD6Chunk078_component2 compactSamplesD6Chunk078_component3

end Goldbach.DS6.Finite
