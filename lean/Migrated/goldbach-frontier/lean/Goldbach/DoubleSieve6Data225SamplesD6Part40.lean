import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk079 : List (CompactSampleData 6) := [
  ⟨⟨![8638, 9272, 9384, 9552, 10846, 13508], 17⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9520000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![6416, 7190, 7274, 7316, 9119, 9485], 13⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk079_component0_pos : compactSamplesD6Chunk079.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk079_component0_neg : compactSamplesD6Chunk079.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk079_component0 : compactSamplesD6Chunk079.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk079_component0_pos compactSamplesD6Chunk079_component0_neg

theorem compactSamplesD6Chunk079_component1_pos : compactSamplesD6Chunk079.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk079_component1_neg : compactSamplesD6Chunk079.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk079_component1 : compactSamplesD6Chunk079.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk079_component1_pos compactSamplesD6Chunk079_component1_neg

theorem compactSamplesD6Chunk079_component2_pos : compactSamplesD6Chunk079.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk079_component2_neg : compactSamplesD6Chunk079.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk079_component2 : compactSamplesD6Chunk079.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk079_component2_pos compactSamplesD6Chunk079_component2_neg

theorem compactSamplesD6Chunk079_component3_pos : compactSamplesD6Chunk079.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk079_component3_neg : compactSamplesD6Chunk079.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk079_component3 : compactSamplesD6Chunk079.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk079_component3_pos compactSamplesD6Chunk079_component3_neg

theorem compactSamplesD6Chunk079_checked : compactSamplesD6Chunk079.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk079_component0 compactSamplesD6Chunk079_component1 compactSamplesD6Chunk079_component2 compactSamplesD6Chunk079_component3

def compactSamplesD6Chunk080 : List (CompactSampleData 6) := [
  ⟨⟨![5024, 5520, 5576, 5632, 6876, 7372], 10⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5024, 5492, 5604, 5632, 6820, 7428], 10⟩, ⟨⟨9380000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk080_component0_pos : compactSamplesD6Chunk080.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk080_component0_neg : compactSamplesD6Chunk080.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk080_component0 : compactSamplesD6Chunk080.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk080_component0_pos compactSamplesD6Chunk080_component0_neg

theorem compactSamplesD6Chunk080_component1_pos : compactSamplesD6Chunk080.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk080_component1_neg : compactSamplesD6Chunk080.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk080_component1 : compactSamplesD6Chunk080.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk080_component1_pos compactSamplesD6Chunk080_component1_neg

theorem compactSamplesD6Chunk080_component2_pos : compactSamplesD6Chunk080.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk080_component2_neg : compactSamplesD6Chunk080.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk080_component2 : compactSamplesD6Chunk080.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk080_component2_pos compactSamplesD6Chunk080_component2_neg

theorem compactSamplesD6Chunk080_component3_pos : compactSamplesD6Chunk080.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk080_component3_neg : compactSamplesD6Chunk080.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk080_component3 : compactSamplesD6Chunk080.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk080_component3_pos compactSamplesD6Chunk080_component3_neg

theorem compactSamplesD6Chunk080_checked : compactSamplesD6Chunk080.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk080_component0 compactSamplesD6Chunk080_component1 compactSamplesD6Chunk080_component2 compactSamplesD6Chunk080_component3

end Goldbach.DS6.Finite
