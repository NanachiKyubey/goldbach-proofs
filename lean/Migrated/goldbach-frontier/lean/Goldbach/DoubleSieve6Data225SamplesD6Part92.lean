import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk183 : List (CompactSampleData 6) := [
  ⟨⟨![3786, 3897, 4119, 4602, 4787, 7609], 8⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![4287, 4324, 4583, 5168, 5427, 8611], 9⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7203698414, 7073174640⟩⟩⟩]

theorem compactSamplesD6Chunk183_component0_pos : compactSamplesD6Chunk183.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk183_component0_neg : compactSamplesD6Chunk183.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk183_component0 : compactSamplesD6Chunk183.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk183_component0_pos compactSamplesD6Chunk183_component0_neg

theorem compactSamplesD6Chunk183_component1_pos : compactSamplesD6Chunk183.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk183_component1_neg : compactSamplesD6Chunk183.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk183_component1 : compactSamplesD6Chunk183.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk183_component1_pos compactSamplesD6Chunk183_component1_neg

theorem compactSamplesD6Chunk183_component2_pos : compactSamplesD6Chunk183.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk183_component2_neg : compactSamplesD6Chunk183.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk183_component2 : compactSamplesD6Chunk183.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk183_component2_pos compactSamplesD6Chunk183_component2_neg

theorem compactSamplesD6Chunk183_component3_pos : compactSamplesD6Chunk183.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk183_component3_neg : compactSamplesD6Chunk183.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk183_component3 : compactSamplesD6Chunk183.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk183_component3_pos compactSamplesD6Chunk183_component3_neg

theorem compactSamplesD6Chunk183_checked : compactSamplesD6Chunk183.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk183_component0 compactSamplesD6Chunk183_component1 compactSamplesD6Chunk183_component2 compactSamplesD6Chunk183_component3

def compactSamplesD6Chunk184 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3897, 4156, 4602, 4750, 7572], 8⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7203698414, 7063254008⟩⟩⟩,
  ⟨⟨![3823, 3934, 4082, 4602, 4824, 7535], 8⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7203698414, 7063254008⟩⟩⟩]

theorem compactSamplesD6Chunk184_component0_pos : compactSamplesD6Chunk184.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk184_component0_neg : compactSamplesD6Chunk184.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk184_component0 : compactSamplesD6Chunk184.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk184_component0_pos compactSamplesD6Chunk184_component0_neg

theorem compactSamplesD6Chunk184_component1_pos : compactSamplesD6Chunk184.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk184_component1_neg : compactSamplesD6Chunk184.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk184_component1 : compactSamplesD6Chunk184.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk184_component1_pos compactSamplesD6Chunk184_component1_neg

theorem compactSamplesD6Chunk184_component2_pos : compactSamplesD6Chunk184.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk184_component2_neg : compactSamplesD6Chunk184.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk184_component2 : compactSamplesD6Chunk184.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk184_component2_pos compactSamplesD6Chunk184_component2_neg

theorem compactSamplesD6Chunk184_component3_pos : compactSamplesD6Chunk184.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk184_component3_neg : compactSamplesD6Chunk184.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk184_component3 : compactSamplesD6Chunk184.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk184_component3_pos compactSamplesD6Chunk184_component3_neg

theorem compactSamplesD6Chunk184_checked : compactSamplesD6Chunk184.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk184_component0 compactSamplesD6Chunk184_component1 compactSamplesD6Chunk184_component2 compactSamplesD6Chunk184_component3

end Goldbach.DS6.Finite
