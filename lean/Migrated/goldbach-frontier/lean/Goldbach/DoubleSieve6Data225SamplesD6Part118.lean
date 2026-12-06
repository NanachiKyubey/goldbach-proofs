import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk235 : List (CompactSampleData 6) := [
  ⟨⟨![5728, 6854, 6961, 7294, 7678, 8685], 12⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2453333328, 2400000000⟩, ⟨2406666668, 2350222224⟩⟩⟩,
  ⟨⟨![4840, 5708, 5835, 5914, 6330, 7373], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2446666662, 2400000000⟩, ⟨2410000002, 2356444446⟩⟩⟩]

theorem compactSamplesD6Chunk235_component0_pos : compactSamplesD6Chunk235.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk235_component0_neg : compactSamplesD6Chunk235.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk235_component0 : compactSamplesD6Chunk235.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk235_component0_pos compactSamplesD6Chunk235_component0_neg

theorem compactSamplesD6Chunk235_component1_pos : compactSamplesD6Chunk235.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk235_component1_neg : compactSamplesD6Chunk235.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk235_component1 : compactSamplesD6Chunk235.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk235_component1_pos compactSamplesD6Chunk235_component1_neg

theorem compactSamplesD6Chunk235_component2_pos : compactSamplesD6Chunk235.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk235_component2_neg : compactSamplesD6Chunk235.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk235_component2 : compactSamplesD6Chunk235.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk235_component2_pos compactSamplesD6Chunk235_component2_neg

theorem compactSamplesD6Chunk235_component3_pos : compactSamplesD6Chunk235.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk235_component3_neg : compactSamplesD6Chunk235.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk235_component3 : compactSamplesD6Chunk235.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk235_component3_pos compactSamplesD6Chunk235_component3_neg

theorem compactSamplesD6Chunk235_checked : compactSamplesD6Chunk235.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk235_component0 compactSamplesD6Chunk235_component1 compactSamplesD6Chunk235_component2 compactSamplesD6Chunk235_component3

def compactSamplesD6Chunk236 : List (CompactSampleData 6) := [
  ⟨⟨![4891, 5708, 5756, 5835, 6279, 7531], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩,
  ⟨⟨![12673, 14996, 15713, 16515, 16703, 17000], 26⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2466666660, 2400000000⟩, ⟨2400000000, 2337777780⟩⟩⟩]

theorem compactSamplesD6Chunk236_component0_pos : compactSamplesD6Chunk236.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk236_component0_neg : compactSamplesD6Chunk236.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk236_component0 : compactSamplesD6Chunk236.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk236_component0_pos compactSamplesD6Chunk236_component0_neg

theorem compactSamplesD6Chunk236_component1_pos : compactSamplesD6Chunk236.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk236_component1_neg : compactSamplesD6Chunk236.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk236_component1 : compactSamplesD6Chunk236.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk236_component1_pos compactSamplesD6Chunk236_component1_neg

theorem compactSamplesD6Chunk236_component2_pos : compactSamplesD6Chunk236.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk236_component2_neg : compactSamplesD6Chunk236.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk236_component2 : compactSamplesD6Chunk236.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk236_component2_pos compactSamplesD6Chunk236_component2_neg

theorem compactSamplesD6Chunk236_component3_pos : compactSamplesD6Chunk236.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk236_component3_neg : compactSamplesD6Chunk236.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk236_component3 : compactSamplesD6Chunk236.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk236_component3_pos compactSamplesD6Chunk236_component3_neg

theorem compactSamplesD6Chunk236_checked : compactSamplesD6Chunk236.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk236_component0 compactSamplesD6Chunk236_component1 compactSamplesD6Chunk236_component2 compactSamplesD6Chunk236_component3

end Goldbach.DS6.Finite
