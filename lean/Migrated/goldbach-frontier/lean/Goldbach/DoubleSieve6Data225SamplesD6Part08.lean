import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk015 : List (CompactSampleData 6) := [
  ⟨⟨![8574, 9341, 9475, 9542, 9886, 17982], 18⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11771111188⟩⟩⟩,
  ⟨⟨![8641, 9274, 9408, 9475, 9886, 18116], 18⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11760000076⟩⟩⟩]

theorem compactSamplesD6Chunk015_component0_pos : compactSamplesD6Chunk015.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk015_component0_neg : compactSamplesD6Chunk015.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk015_component0 : compactSamplesD6Chunk015.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk015_component0_pos compactSamplesD6Chunk015_component0_neg

theorem compactSamplesD6Chunk015_component1_pos : compactSamplesD6Chunk015.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk015_component1_neg : compactSamplesD6Chunk015.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk015_component1 : compactSamplesD6Chunk015.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk015_component1_pos compactSamplesD6Chunk015_component1_neg

theorem compactSamplesD6Chunk015_component2_pos : compactSamplesD6Chunk015.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk015_component2_neg : compactSamplesD6Chunk015.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk015_component2 : compactSamplesD6Chunk015.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk015_component2_pos compactSamplesD6Chunk015_component2_neg

theorem compactSamplesD6Chunk015_component3_pos : compactSamplesD6Chunk015.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk015_component3_neg : compactSamplesD6Chunk015.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk015_component3 : compactSamplesD6Chunk015.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk015_component3_pos compactSamplesD6Chunk015_component3_neg

theorem compactSamplesD6Chunk015_checked : compactSamplesD6Chunk015.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk015_component0 compactSamplesD6Chunk015_component1 compactSamplesD6Chunk015_component2 compactSamplesD6Chunk015_component3

def compactSamplesD6Chunk016 : List (CompactSampleData 6) := [
  ⟨⟨![6892, 7112, 7200, 7420, 7464, 14312], 14⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11748888964⟩⟩⟩,
  ⟨⟨![6785, 7228, 7362, 7496, 7738, 13791], 14⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11782222300⟩⟩⟩]

theorem compactSamplesD6Chunk016_component0_pos : compactSamplesD6Chunk016.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk016_component0_neg : compactSamplesD6Chunk016.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk016_component0 : compactSamplesD6Chunk016.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk016_component0_pos compactSamplesD6Chunk016_component0_neg

theorem compactSamplesD6Chunk016_component1_pos : compactSamplesD6Chunk016.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk016_component1_neg : compactSamplesD6Chunk016.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk016_component1 : compactSamplesD6Chunk016.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk016_component1_pos compactSamplesD6Chunk016_component1_neg

theorem compactSamplesD6Chunk016_component2_pos : compactSamplesD6Chunk016.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk016_component2_neg : compactSamplesD6Chunk016.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk016_component2 : compactSamplesD6Chunk016.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk016_component2_pos compactSamplesD6Chunk016_component2_neg

theorem compactSamplesD6Chunk016_component3_pos : compactSamplesD6Chunk016.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk016_component3_neg : compactSamplesD6Chunk016.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk016_component3 : compactSamplesD6Chunk016.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk016_component3_pos compactSamplesD6Chunk016_component3_neg

theorem compactSamplesD6Chunk016_checked : compactSamplesD6Chunk016.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk016_component0 compactSamplesD6Chunk016_component1 compactSamplesD6Chunk016_component2 compactSamplesD6Chunk016_component3

end Goldbach.DS6.Finite
