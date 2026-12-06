import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk237 : List (CompactSampleData 6) := [
  ⟨⟨![11487, 13188, 13471, 14407, 14952, 15295], 23⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩,
  ⟨⟨![10106, 11442, 11595, 12592, 12796, 13469], 20⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩]

theorem compactSamplesD6Chunk237_component0_pos : compactSamplesD6Chunk237.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk237_component0_neg : compactSamplesD6Chunk237.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk237_component0 : compactSamplesD6Chunk237.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk237_component0_pos compactSamplesD6Chunk237_component0_neg

theorem compactSamplesD6Chunk237_component1_pos : compactSamplesD6Chunk237.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk237_component1_neg : compactSamplesD6Chunk237.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk237_component1 : compactSamplesD6Chunk237.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk237_component1_pos compactSamplesD6Chunk237_component1_neg

theorem compactSamplesD6Chunk237_component2_pos : compactSamplesD6Chunk237.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk237_component2_neg : compactSamplesD6Chunk237.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk237_component2 : compactSamplesD6Chunk237.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk237_component2_pos compactSamplesD6Chunk237_component2_neg

theorem compactSamplesD6Chunk237_component3_pos : compactSamplesD6Chunk237.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk237_component3_neg : compactSamplesD6Chunk237.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk237_component3 : compactSamplesD6Chunk237.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk237_component3_pos compactSamplesD6Chunk237_component3_neg

theorem compactSamplesD6Chunk237_checked : compactSamplesD6Chunk237.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk237_component0 compactSamplesD6Chunk237_component1 compactSamplesD6Chunk237_component2 compactSamplesD6Chunk237_component3

def compactSamplesD6Chunk238 : List (CompactSampleData 6) := [
  ⟨⟨![7310, 7998, 8072, 8945, 9019, 9056], 14⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩,
  ⟨⟨![3058, 3430, 3515, 3617, 3719, 4261], 6⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩]

theorem compactSamplesD6Chunk238_component0_pos : compactSamplesD6Chunk238.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk238_component0_neg : compactSamplesD6Chunk238.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk238_component0 : compactSamplesD6Chunk238.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk238_component0_pos compactSamplesD6Chunk238_component0_neg

theorem compactSamplesD6Chunk238_component1_pos : compactSamplesD6Chunk238.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk238_component1_neg : compactSamplesD6Chunk238.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk238_component1 : compactSamplesD6Chunk238.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk238_component1_pos compactSamplesD6Chunk238_component1_neg

theorem compactSamplesD6Chunk238_component2_pos : compactSamplesD6Chunk238.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk238_component2_neg : compactSamplesD6Chunk238.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk238_component2 : compactSamplesD6Chunk238.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk238_component2_pos compactSamplesD6Chunk238_component2_neg

theorem compactSamplesD6Chunk238_component3_pos : compactSamplesD6Chunk238.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk238_component3_neg : compactSamplesD6Chunk238.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk238_component3 : compactSamplesD6Chunk238.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk238_component3_pos compactSamplesD6Chunk238_component3_neg

theorem compactSamplesD6Chunk238_checked : compactSamplesD6Chunk238.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk238_component0 compactSamplesD6Chunk238_component1 compactSamplesD6Chunk238_component2 compactSamplesD6Chunk238_component3

end Goldbach.DS6.Finite
