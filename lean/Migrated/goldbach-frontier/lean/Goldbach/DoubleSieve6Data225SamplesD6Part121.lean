import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk241 : List (CompactSampleData 6) := [
  ⟨⟨![7384, 7998, 8109, 8908, 8982, 9019], 14⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩,
  ⟨⟨![3647, 3996, 4166, 4217, 4319, 4855], 7⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩]

theorem compactSamplesD6Chunk241_component0_pos : compactSamplesD6Chunk241.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk241_component0_neg : compactSamplesD6Chunk241.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk241_component0 : compactSamplesD6Chunk241.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk241_component0_pos compactSamplesD6Chunk241_component0_neg

theorem compactSamplesD6Chunk241_component1_pos : compactSamplesD6Chunk241.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk241_component1_neg : compactSamplesD6Chunk241.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk241_component1 : compactSamplesD6Chunk241.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk241_component1_pos compactSamplesD6Chunk241_component1_neg

theorem compactSamplesD6Chunk241_component2_pos : compactSamplesD6Chunk241.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk241_component2_neg : compactSamplesD6Chunk241.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk241_component2 : compactSamplesD6Chunk241.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk241_component2_pos compactSamplesD6Chunk241_component2_neg

theorem compactSamplesD6Chunk241_component3_pos : compactSamplesD6Chunk241.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk241_component3_neg : compactSamplesD6Chunk241.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk241_component3 : compactSamplesD6Chunk241.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk241_component3_pos compactSamplesD6Chunk241_component3_neg

theorem compactSamplesD6Chunk241_checked : compactSamplesD6Chunk241.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk241_component0 compactSamplesD6Chunk241_component1 compactSamplesD6Chunk241_component2 compactSamplesD6Chunk241_component3

def compactSamplesD6Chunk242 : List (CompactSampleData 6) := [
  ⟨⟨![3160, 3430, 3498, 3549, 3651, 4312], 6⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩,
  ⟨⟨![11916, 12975, 13223, 13590, 13669, 13827], 22⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩]

theorem compactSamplesD6Chunk242_component0_pos : compactSamplesD6Chunk242.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk242_component0_neg : compactSamplesD6Chunk242.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk242_component0 : compactSamplesD6Chunk242.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk242_component0_pos compactSamplesD6Chunk242_component0_neg

theorem compactSamplesD6Chunk242_component1_pos : compactSamplesD6Chunk242.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk242_component1_neg : compactSamplesD6Chunk242.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk242_component1 : compactSamplesD6Chunk242.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk242_component1_pos compactSamplesD6Chunk242_component1_neg

theorem compactSamplesD6Chunk242_component2_pos : compactSamplesD6Chunk242.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk242_component2_neg : compactSamplesD6Chunk242.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk242_component2 : compactSamplesD6Chunk242.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk242_component2_pos compactSamplesD6Chunk242_component2_neg

theorem compactSamplesD6Chunk242_component3_pos : compactSamplesD6Chunk242.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk242_component3_neg : compactSamplesD6Chunk242.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk242_component3 : compactSamplesD6Chunk242.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk242_component3_pos compactSamplesD6Chunk242_component3_neg

theorem compactSamplesD6Chunk242_checked : compactSamplesD6Chunk242.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk242_component0 compactSamplesD6Chunk242_component1 compactSamplesD6Chunk242_component2 compactSamplesD6Chunk242_component3

end Goldbach.DS6.Finite
