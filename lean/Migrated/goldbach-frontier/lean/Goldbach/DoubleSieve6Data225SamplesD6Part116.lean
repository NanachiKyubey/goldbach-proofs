import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk231 : List (CompactSampleData 6) := [
  ⟨⟨![5584, 7424, 7488, 7520, 7584, 7600], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩,
  ⟨⟨![7503, 9498, 9817, 9955, 10082, 10745], 16⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩]

theorem compactSamplesD6Chunk231_component0_pos : compactSamplesD6Chunk231.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk231_component0_neg : compactSamplesD6Chunk231.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk231_component0 : compactSamplesD6Chunk231.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk231_component0_pos compactSamplesD6Chunk231_component0_neg

theorem compactSamplesD6Chunk231_component1_pos : compactSamplesD6Chunk231.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk231_component1_neg : compactSamplesD6Chunk231.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk231_component1 : compactSamplesD6Chunk231.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk231_component1_pos compactSamplesD6Chunk231_component1_neg

theorem compactSamplesD6Chunk231_component2_pos : compactSamplesD6Chunk231.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk231_component2_neg : compactSamplesD6Chunk231.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk231_component2 : compactSamplesD6Chunk231.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk231_component2_pos compactSamplesD6Chunk231_component2_neg

theorem compactSamplesD6Chunk231_component3_pos : compactSamplesD6Chunk231.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk231_component3_neg : compactSamplesD6Chunk231.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk231_component3 : compactSamplesD6Chunk231.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk231_component3_pos compactSamplesD6Chunk231_component3_neg

theorem compactSamplesD6Chunk231_checked : compactSamplesD6Chunk231.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk231_component0 compactSamplesD6Chunk231_component1 compactSamplesD6Chunk231_component2 compactSamplesD6Chunk231_component3

def compactSamplesD6Chunk232 : List (CompactSampleData 6) := [
  ⟨⟨![4703, 5790, 5999, 6105, 6274, 7129], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩,
  ⟨⟨![5654, 6888, 7046, 7356, 7508, 8748], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩]

theorem compactSamplesD6Chunk232_component0_pos : compactSamplesD6Chunk232.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk232_component0_neg : compactSamplesD6Chunk232.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk232_component0 : compactSamplesD6Chunk232.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk232_component0_pos compactSamplesD6Chunk232_component0_neg

theorem compactSamplesD6Chunk232_component1_pos : compactSamplesD6Chunk232.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk232_component1_neg : compactSamplesD6Chunk232.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk232_component1 : compactSamplesD6Chunk232.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk232_component1_pos compactSamplesD6Chunk232_component1_neg

theorem compactSamplesD6Chunk232_component2_pos : compactSamplesD6Chunk232.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk232_component2_neg : compactSamplesD6Chunk232.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk232_component2 : compactSamplesD6Chunk232.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk232_component2_pos compactSamplesD6Chunk232_component2_neg

theorem compactSamplesD6Chunk232_component3_pos : compactSamplesD6Chunk232.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk232_component3_neg : compactSamplesD6Chunk232.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk232_component3 : compactSamplesD6Chunk232.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk232_component3_pos compactSamplesD6Chunk232_component3_neg

theorem compactSamplesD6Chunk232_checked : compactSamplesD6Chunk232.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk232_component0 compactSamplesD6Chunk232_component1 compactSamplesD6Chunk232_component2 compactSamplesD6Chunk232_component3

end Goldbach.DS6.Finite
