import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk025 : List (CompactSampleData 6) := [
  ⟨⟨![10200, 10413, 10700, 10950, 11440, 21897], 21⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11970000000⟩, ⟨12002222222, 11733333406⟩⟩⟩,
  ⟨⟨![4860, 4916, 5216, 5272, 5632, 10104], 10⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11777777854⟩⟩⟩]

theorem compactSamplesD6Chunk025_component0_pos : compactSamplesD6Chunk025.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk025_component0_neg : compactSamplesD6Chunk025.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk025_component0 : compactSamplesD6Chunk025.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk025_component0_pos compactSamplesD6Chunk025_component0_neg

theorem compactSamplesD6Chunk025_component1_pos : compactSamplesD6Chunk025.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk025_component1_neg : compactSamplesD6Chunk025.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk025_component1 : compactSamplesD6Chunk025.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk025_component1_pos compactSamplesD6Chunk025_component1_neg

theorem compactSamplesD6Chunk025_component2_pos : compactSamplesD6Chunk025.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk025_component2_neg : compactSamplesD6Chunk025.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk025_component2 : compactSamplesD6Chunk025.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk025_component2_pos compactSamplesD6Chunk025_component2_neg

theorem compactSamplesD6Chunk025_component3_pos : compactSamplesD6Chunk025.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk025_component3_neg : compactSamplesD6Chunk025.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk025_component3 : compactSamplesD6Chunk025.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk025_component3_pos compactSamplesD6Chunk025_component3_neg

theorem compactSamplesD6Chunk025_checked : compactSamplesD6Chunk025.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk025_component0 compactSamplesD6Chunk025_component1 compactSamplesD6Chunk025_component2 compactSamplesD6Chunk025_component3

def compactSamplesD6Chunk026 : List (CompactSampleData 6) := [
  ⟨⟨![11246, 11459, 11584, 11834, 12528, 24149], 23⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11722222294⟩⟩⟩,
  ⟨⟨![3006, 3034, 3048, 3076, 3382, 6054], 6⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11788888966⟩⟩⟩]

theorem compactSamplesD6Chunk026_component0_pos : compactSamplesD6Chunk026.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk026_component0_neg : compactSamplesD6Chunk026.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk026_component0 : compactSamplesD6Chunk026.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk026_component0_pos compactSamplesD6Chunk026_component0_neg

theorem compactSamplesD6Chunk026_component1_pos : compactSamplesD6Chunk026.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk026_component1_neg : compactSamplesD6Chunk026.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk026_component1 : compactSamplesD6Chunk026.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk026_component1_pos compactSamplesD6Chunk026_component1_neg

theorem compactSamplesD6Chunk026_component2_pos : compactSamplesD6Chunk026.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk026_component2_neg : compactSamplesD6Chunk026.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk026_component2 : compactSamplesD6Chunk026.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk026_component2_pos compactSamplesD6Chunk026_component2_neg

theorem compactSamplesD6Chunk026_component3_pos : compactSamplesD6Chunk026.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk026_component3_neg : compactSamplesD6Chunk026.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk026_component3 : compactSamplesD6Chunk026.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk026_component3_pos compactSamplesD6Chunk026_component3_neg

theorem compactSamplesD6Chunk026_checked : compactSamplesD6Chunk026.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk026_component0 compactSamplesD6Chunk026_component1 compactSamplesD6Chunk026_component2 compactSamplesD6Chunk026_component3

end Goldbach.DS6.Finite
