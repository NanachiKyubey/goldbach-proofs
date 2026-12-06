import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk245 : List (CompactSampleData 6) := [
  ⟨⟨![5486, 5728, 5796, 5898, 6102, 6990], 10⟩, ⟨⟨2570000000, 2770000000⟩, ⟨2631111120, 2675555540⟩, ⟨2439999996, 2400000000⟩, ⟨2413333336, 2362666668⟩⟩⟩,
  ⟨⟨![6260, 6583, 6634, 6685, 6702, 6736], 11⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩]

theorem compactSamplesD6Chunk245_component0_pos : compactSamplesD6Chunk245.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk245_component0_neg : compactSamplesD6Chunk245.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk245_component0 : compactSamplesD6Chunk245.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk245_component0_pos compactSamplesD6Chunk245_component0_neg

theorem compactSamplesD6Chunk245_component1_pos : compactSamplesD6Chunk245.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk245_component1_neg : compactSamplesD6Chunk245.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk245_component1 : compactSamplesD6Chunk245.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk245_component1_pos compactSamplesD6Chunk245_component1_neg

theorem compactSamplesD6Chunk245_component2_pos : compactSamplesD6Chunk245.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk245_component2_neg : compactSamplesD6Chunk245.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk245_component2 : compactSamplesD6Chunk245.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk245_component2_pos compactSamplesD6Chunk245_component2_neg

theorem compactSamplesD6Chunk245_component3_pos : compactSamplesD6Chunk245.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk245_component3_neg : compactSamplesD6Chunk245.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk245_component3 : compactSamplesD6Chunk245.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk245_component3_pos compactSamplesD6Chunk245_component3_neg

theorem compactSamplesD6Chunk245_checked : compactSamplesD6Chunk245.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk245_component0 compactSamplesD6Chunk245_component1 compactSamplesD6Chunk245_component2 compactSamplesD6Chunk245_component3

def compactSamplesD6Chunk246 : List (CompactSampleData 6) := [
  ⟨⟨![3996, 4115, 4166, 4217, 4336, 4370], 7⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩,
  ⟨⟨![3996, 4081, 4132, 4234, 4336, 4421], 7⟩, ⟨⟨320000000, 520000000⟩, ⟨186666680, 204444436⟩, ⟨0, 0⟩, ⟨33333340, 0⟩⟩⟩]

theorem compactSamplesD6Chunk246_component0_pos : compactSamplesD6Chunk246.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk246_component0_neg : compactSamplesD6Chunk246.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk246_component0 : compactSamplesD6Chunk246.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk246_component0_pos compactSamplesD6Chunk246_component0_neg

theorem compactSamplesD6Chunk246_component1_pos : compactSamplesD6Chunk246.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk246_component1_neg : compactSamplesD6Chunk246.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk246_component1 : compactSamplesD6Chunk246.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk246_component1_pos compactSamplesD6Chunk246_component1_neg

theorem compactSamplesD6Chunk246_component2_pos : compactSamplesD6Chunk246.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk246_component2_neg : compactSamplesD6Chunk246.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk246_component2 : compactSamplesD6Chunk246.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk246_component2_pos compactSamplesD6Chunk246_component2_neg

theorem compactSamplesD6Chunk246_component3_pos : compactSamplesD6Chunk246.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk246_component3_neg : compactSamplesD6Chunk246.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk246_component3 : compactSamplesD6Chunk246.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk246_component3_pos compactSamplesD6Chunk246_component3_neg

theorem compactSamplesD6Chunk246_checked : compactSamplesD6Chunk246.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk246_component0 compactSamplesD6Chunk246_component1 compactSamplesD6Chunk246_component2 compactSamplesD6Chunk246_component3

end Goldbach.DS6.Finite
