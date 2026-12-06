import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk239 : List (CompactSampleData 6) := [
  ⟨⟨![3109, 3430, 3464, 3566, 3668, 4363], 6⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩,
  ⟨⟨![12969, 14926, 15937, 16421, 16567, 16780], 26⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩]

theorem compactSamplesD6Chunk239_component0_pos : compactSamplesD6Chunk239.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk239_component0_neg : compactSamplesD6Chunk239.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk239_component0 : compactSamplesD6Chunk239.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk239_component0_pos compactSamplesD6Chunk239_component0_neg

theorem compactSamplesD6Chunk239_component1_pos : compactSamplesD6Chunk239.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk239_component1_neg : compactSamplesD6Chunk239.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk239_component1 : compactSamplesD6Chunk239.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk239_component1_pos compactSamplesD6Chunk239_component1_neg

theorem compactSamplesD6Chunk239_component2_pos : compactSamplesD6Chunk239.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk239_component2_neg : compactSamplesD6Chunk239.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk239_component2 : compactSamplesD6Chunk239.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk239_component2_pos compactSamplesD6Chunk239_component2_neg

theorem compactSamplesD6Chunk239_component3_pos : compactSamplesD6Chunk239.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk239_component3_neg : compactSamplesD6Chunk239.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk239_component3 : compactSamplesD6Chunk239.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk239_component3_pos compactSamplesD6Chunk239_component3_neg

theorem compactSamplesD6Chunk239_checked : compactSamplesD6Chunk239.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk239_component0 compactSamplesD6Chunk239_component1 compactSamplesD6Chunk239_component2 compactSamplesD6Chunk239_component3

def compactSamplesD6Chunk240 : List (CompactSampleData 6) := [
  ⟨⟨![9853, 10896, 11262, 11764, 12197, 12428], 19⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩,
  ⟨⟨![8375, 9164, 9377, 9995, 10171, 10518], 16⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩]

theorem compactSamplesD6Chunk240_component0_pos : compactSamplesD6Chunk240.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk240_component0_neg : compactSamplesD6Chunk240.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk240_component0 : compactSamplesD6Chunk240.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk240_component0_pos compactSamplesD6Chunk240_component0_neg

theorem compactSamplesD6Chunk240_component1_pos : compactSamplesD6Chunk240.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk240_component1_neg : compactSamplesD6Chunk240.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk240_component1 : compactSamplesD6Chunk240.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk240_component1_pos compactSamplesD6Chunk240_component1_neg

theorem compactSamplesD6Chunk240_component2_pos : compactSamplesD6Chunk240.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk240_component2_neg : compactSamplesD6Chunk240.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk240_component2 : compactSamplesD6Chunk240.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk240_component2_pos compactSamplesD6Chunk240_component2_neg

theorem compactSamplesD6Chunk240_component3_pos : compactSamplesD6Chunk240.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk240_component3_neg : compactSamplesD6Chunk240.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk240_component3 : compactSamplesD6Chunk240.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk240_component3_pos compactSamplesD6Chunk240_component3_neg

theorem compactSamplesD6Chunk240_checked : compactSamplesD6Chunk240.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk240_component0 compactSamplesD6Chunk240_component1 compactSamplesD6Chunk240_component2 compactSamplesD6Chunk240_component3

end Goldbach.DS6.Finite
