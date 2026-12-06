import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk243 : List (CompactSampleData 6) := [
  ⟨⟨![10248, 11015, 11205, 11600, 12073, 12259], 19⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩,
  ⟨⟨![9744, 10381, 10520, 11082, 11360, 11713], 18⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩]

theorem compactSamplesD6Chunk243_component0_pos : compactSamplesD6Chunk243.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk243_component0_neg : compactSamplesD6Chunk243.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk243_component0 : compactSamplesD6Chunk243.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk243_component0_pos compactSamplesD6Chunk243_component0_neg

theorem compactSamplesD6Chunk243_component1_pos : compactSamplesD6Chunk243.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk243_component1_neg : compactSamplesD6Chunk243.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk243_component1 : compactSamplesD6Chunk243.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk243_component1_pos compactSamplesD6Chunk243_component1_neg

theorem compactSamplesD6Chunk243_component2_pos : compactSamplesD6Chunk243.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk243_component2_neg : compactSamplesD6Chunk243.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk243_component2 : compactSamplesD6Chunk243.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk243_component2_pos compactSamplesD6Chunk243_component2_neg

theorem compactSamplesD6Chunk243_component3_pos : compactSamplesD6Chunk243.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk243_component3_neg : compactSamplesD6Chunk243.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk243_component3 : compactSamplesD6Chunk243.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk243_component3_pos compactSamplesD6Chunk243_component3_neg

theorem compactSamplesD6Chunk243_checked : compactSamplesD6Chunk243.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk243_component0 compactSamplesD6Chunk243_component1 compactSamplesD6Chunk243_component2 compactSamplesD6Chunk243_component3

def compactSamplesD6Chunk244 : List (CompactSampleData 6) := [
  ⟨⟨![9240, 9747, 9835, 10646, 10822, 10910], 17⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩,
  ⟨⟨![5486, 5728, 5898, 6000, 6204, 6684], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩]

theorem compactSamplesD6Chunk244_component0_pos : compactSamplesD6Chunk244.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk244_component0_neg : compactSamplesD6Chunk244.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk244_component0 : compactSamplesD6Chunk244.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk244_component0_pos compactSamplesD6Chunk244_component0_neg

theorem compactSamplesD6Chunk244_component1_pos : compactSamplesD6Chunk244.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk244_component1_neg : compactSamplesD6Chunk244.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk244_component1 : compactSamplesD6Chunk244.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk244_component1_pos compactSamplesD6Chunk244_component1_neg

theorem compactSamplesD6Chunk244_component2_pos : compactSamplesD6Chunk244.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk244_component2_neg : compactSamplesD6Chunk244.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk244_component2 : compactSamplesD6Chunk244.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk244_component2_pos compactSamplesD6Chunk244_component2_neg

theorem compactSamplesD6Chunk244_component3_pos : compactSamplesD6Chunk244.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk244_component3_neg : compactSamplesD6Chunk244.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk244_component3 : compactSamplesD6Chunk244.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk244_component3_pos compactSamplesD6Chunk244_component3_neg

theorem compactSamplesD6Chunk244_checked : compactSamplesD6Chunk244.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk244_component0 compactSamplesD6Chunk244_component1 compactSamplesD6Chunk244_component2 compactSamplesD6Chunk244_component3

end Goldbach.DS6.Finite
