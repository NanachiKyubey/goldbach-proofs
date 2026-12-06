import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk187 : List (CompactSampleData 6) := [
  ⟨⟨![4700, 4820, 5446, 5757, 5877, 9400], 10⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7063254008⟩⟩⟩,
  ⟨⟨![2821, 2969, 3043, 3470, 3692, 5605], 6⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7063254008⟩⟩⟩]

theorem compactSamplesD6Chunk187_component0_pos : compactSamplesD6Chunk187.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk187_component0_neg : compactSamplesD6Chunk187.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk187_component0 : compactSamplesD6Chunk187.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk187_component0_pos compactSamplesD6Chunk187_component0_neg

theorem compactSamplesD6Chunk187_component1_pos : compactSamplesD6Chunk187.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk187_component1_neg : compactSamplesD6Chunk187.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk187_component1 : compactSamplesD6Chunk187.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk187_component1_pos compactSamplesD6Chunk187_component1_neg

theorem compactSamplesD6Chunk187_component2_pos : compactSamplesD6Chunk187.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk187_component2_neg : compactSamplesD6Chunk187.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk187_component2 : compactSamplesD6Chunk187.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk187_component2_pos compactSamplesD6Chunk187_component2_neg

theorem compactSamplesD6Chunk187_component3_pos : compactSamplesD6Chunk187.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk187_component3_neg : compactSamplesD6Chunk187.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk187_component3 : compactSamplesD6Chunk187.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk187_component3_pos compactSamplesD6Chunk187_component3_neg

theorem compactSamplesD6Chunk187_checked : compactSamplesD6Chunk187.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk187_component0 compactSamplesD6Chunk187_component1 compactSamplesD6Chunk187_component2 compactSamplesD6Chunk187_component3

def compactSamplesD6Chunk188 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3897, 3971, 4602, 4972, 7535], 8⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![3786, 3860, 3934, 4602, 5009, 7609], 8⟩, ⟨⟨7200000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7204071430, 7068214324⟩⟩⟩]

theorem compactSamplesD6Chunk188_component0_pos : compactSamplesD6Chunk188.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk188_component0_neg : compactSamplesD6Chunk188.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk188_component0 : compactSamplesD6Chunk188.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk188_component0_pos compactSamplesD6Chunk188_component0_neg

theorem compactSamplesD6Chunk188_component1_pos : compactSamplesD6Chunk188.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk188_component1_neg : compactSamplesD6Chunk188.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk188_component1 : compactSamplesD6Chunk188.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk188_component1_pos compactSamplesD6Chunk188_component1_neg

theorem compactSamplesD6Chunk188_component2_pos : compactSamplesD6Chunk188.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk188_component2_neg : compactSamplesD6Chunk188.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk188_component2 : compactSamplesD6Chunk188.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk188_component2_pos compactSamplesD6Chunk188_component2_neg

theorem compactSamplesD6Chunk188_component3_pos : compactSamplesD6Chunk188.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk188_component3_neg : compactSamplesD6Chunk188.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk188_component3 : compactSamplesD6Chunk188.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk188_component3_pos compactSamplesD6Chunk188_component3_neg

theorem compactSamplesD6Chunk188_checked : compactSamplesD6Chunk188.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk188_component0 compactSamplesD6Chunk188_component1 compactSamplesD6Chunk188_component2 compactSamplesD6Chunk188_component3

end Goldbach.DS6.Finite
