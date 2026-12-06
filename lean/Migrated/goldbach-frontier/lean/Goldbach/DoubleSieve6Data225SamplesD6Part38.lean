import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk075 : List (CompactSampleData 6) := [
  ⟨⟨![4696, 5436, 5492, 5632, 7222, 7522], 10⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9550000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![3768, 4346, 4374, 4514, 5610, 6188], 8⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9550000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

theorem compactSamplesD6Chunk075_component0_pos : compactSamplesD6Chunk075.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk075_component0_neg : compactSamplesD6Chunk075.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk075_component0 : compactSamplesD6Chunk075.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk075_component0_pos compactSamplesD6Chunk075_component0_neg

theorem compactSamplesD6Chunk075_component1_pos : compactSamplesD6Chunk075.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk075_component1_neg : compactSamplesD6Chunk075.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk075_component1 : compactSamplesD6Chunk075.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk075_component1_pos compactSamplesD6Chunk075_component1_neg

theorem compactSamplesD6Chunk075_component2_pos : compactSamplesD6Chunk075.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk075_component2_neg : compactSamplesD6Chunk075.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk075_component2 : compactSamplesD6Chunk075.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk075_component2_pos compactSamplesD6Chunk075_component2_neg

theorem compactSamplesD6Chunk075_component3_pos : compactSamplesD6Chunk075.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk075_component3_neg : compactSamplesD6Chunk075.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk075_component3 : compactSamplesD6Chunk075.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk075_component3_pos compactSamplesD6Chunk075_component3_neg

theorem compactSamplesD6Chunk075_checked : compactSamplesD6Chunk075.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk075_component0 compactSamplesD6Chunk075_component1 compactSamplesD6Chunk075_component2 compactSamplesD6Chunk075_component3

def compactSamplesD6Chunk076 : List (CompactSampleData 6) := [
  ⟨⟨![2812, 3256, 3312, 3382, 4134, 4704], 6⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9550000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![4696, 5436, 5492, 5632, 6610, 8134], 10⟩, ⟨⟨9400000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9550000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

theorem compactSamplesD6Chunk076_component0_pos : compactSamplesD6Chunk076.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk076_component0_neg : compactSamplesD6Chunk076.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk076_component0 : compactSamplesD6Chunk076.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk076_component0_pos compactSamplesD6Chunk076_component0_neg

theorem compactSamplesD6Chunk076_component1_pos : compactSamplesD6Chunk076.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk076_component1_neg : compactSamplesD6Chunk076.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk076_component1 : compactSamplesD6Chunk076.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk076_component1_pos compactSamplesD6Chunk076_component1_neg

theorem compactSamplesD6Chunk076_component2_pos : compactSamplesD6Chunk076.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk076_component2_neg : compactSamplesD6Chunk076.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk076_component2 : compactSamplesD6Chunk076.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk076_component2_pos compactSamplesD6Chunk076_component2_neg

theorem compactSamplesD6Chunk076_component3_pos : compactSamplesD6Chunk076.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk076_component3_neg : compactSamplesD6Chunk076.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk076_component3 : compactSamplesD6Chunk076.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk076_component3_pos compactSamplesD6Chunk076_component3_neg

theorem compactSamplesD6Chunk076_checked : compactSamplesD6Chunk076.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk076_component0 compactSamplesD6Chunk076_component1 compactSamplesD6Chunk076_component2 compactSamplesD6Chunk076_component3

end Goldbach.DS6.Finite
