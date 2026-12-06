import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk233 : List (CompactSampleData 6) := [
  ⟨⟨![5694, 6874, 7086, 7216, 7428, 8902], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩,
  ⟨⟨![5745, 6874, 6956, 7086, 7326, 9213], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩]

theorem compactSamplesD6Chunk233_component0_pos : compactSamplesD6Chunk233.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk233_component0_neg : compactSamplesD6Chunk233.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk233_component0 : compactSamplesD6Chunk233.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk233_component0_pos compactSamplesD6Chunk233_component0_neg

theorem compactSamplesD6Chunk233_component1_pos : compactSamplesD6Chunk233.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk233_component1_neg : compactSamplesD6Chunk233.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk233_component1 : compactSamplesD6Chunk233.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk233_component1_pos compactSamplesD6Chunk233_component1_neg

theorem compactSamplesD6Chunk233_component2_pos : compactSamplesD6Chunk233.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk233_component2_neg : compactSamplesD6Chunk233.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk233_component2 : compactSamplesD6Chunk233.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk233_component2_pos compactSamplesD6Chunk233_component2_neg

theorem compactSamplesD6Chunk233_component3_pos : compactSamplesD6Chunk233.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk233_component3_neg : compactSamplesD6Chunk233.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk233_component3 : compactSamplesD6Chunk233.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk233_component3_pos compactSamplesD6Chunk233_component3_neg

theorem compactSamplesD6Chunk233_checked : compactSamplesD6Chunk233.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk233_component0 compactSamplesD6Chunk233_component1 compactSamplesD6Chunk233_component2 compactSamplesD6Chunk233_component3

def compactSamplesD6Chunk234 : List (CompactSampleData 6) := [
  ⟨⟨![9909, 12318, 12841, 13085, 13519, 13928], 21⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩,
  ⟨⟨![10041, 12064, 12403, 12763, 13777, 14552], 21⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2459999994, 2400000000⟩, ⟨2403333334, 2344000002⟩⟩⟩]

theorem compactSamplesD6Chunk234_component0_pos : compactSamplesD6Chunk234.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk234_component0_neg : compactSamplesD6Chunk234.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk234_component0 : compactSamplesD6Chunk234.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk234_component0_pos compactSamplesD6Chunk234_component0_neg

theorem compactSamplesD6Chunk234_component1_pos : compactSamplesD6Chunk234.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk234_component1_neg : compactSamplesD6Chunk234.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk234_component1 : compactSamplesD6Chunk234.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk234_component1_pos compactSamplesD6Chunk234_component1_neg

theorem compactSamplesD6Chunk234_component2_pos : compactSamplesD6Chunk234.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk234_component2_neg : compactSamplesD6Chunk234.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk234_component2 : compactSamplesD6Chunk234.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk234_component2_pos compactSamplesD6Chunk234_component2_neg

theorem compactSamplesD6Chunk234_component3_pos : compactSamplesD6Chunk234.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk234_component3_neg : compactSamplesD6Chunk234.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk234_component3 : compactSamplesD6Chunk234.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk234_component3_pos compactSamplesD6Chunk234_component3_neg

theorem compactSamplesD6Chunk234_checked : compactSamplesD6Chunk234.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk234_component0 compactSamplesD6Chunk234_component1 compactSamplesD6Chunk234_component2 compactSamplesD6Chunk234_component3

end Goldbach.DS6.Finite
