import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk175 : List (CompactSampleData 6) := [
  ⟨⟨![6624, 6708, 6750, 7003, 7425, 8690], 12⟩, ⟨⟨7070000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7200000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![2821, 2969, 3043, 3470, 3507, 5790], 6⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7073174640⟩⟩⟩]

theorem compactSamplesD6Chunk175_component0_pos : compactSamplesD6Chunk175.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk175_component0_neg : compactSamplesD6Chunk175.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk175_component0 : compactSamplesD6Chunk175.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk175_component0_pos compactSamplesD6Chunk175_component0_neg

theorem compactSamplesD6Chunk175_component1_pos : compactSamplesD6Chunk175.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk175_component1_neg : compactSamplesD6Chunk175.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk175_component1 : compactSamplesD6Chunk175.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk175_component1_pos compactSamplesD6Chunk175_component1_neg

theorem compactSamplesD6Chunk175_component2_pos : compactSamplesD6Chunk175.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk175_component2_neg : compactSamplesD6Chunk175.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk175_component2 : compactSamplesD6Chunk175.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk175_component2_pos compactSamplesD6Chunk175_component2_neg

theorem compactSamplesD6Chunk175_component3_pos : compactSamplesD6Chunk175.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk175_component3_neg : compactSamplesD6Chunk175.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk175_component3 : compactSamplesD6Chunk175.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk175_component3_pos compactSamplesD6Chunk175_component3_neg

theorem compactSamplesD6Chunk175_checked : compactSamplesD6Chunk175.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk175_component0 compactSamplesD6Chunk175_component1 compactSamplesD6Chunk175_component2 compactSamplesD6Chunk175_component3

def compactSamplesD6Chunk176 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3897, 3971, 4602, 4713, 7794], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7203698414, 7078134956⟩⟩⟩,
  ⟨⟨![4825, 4862, 4936, 5734, 5808, 9835], 10⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7203698414, 7083095272⟩⟩⟩]

theorem compactSamplesD6Chunk176_component0_pos : compactSamplesD6Chunk176.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk176_component0_neg : compactSamplesD6Chunk176.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk176_component0 : compactSamplesD6Chunk176.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk176_component0_pos compactSamplesD6Chunk176_component0_neg

theorem compactSamplesD6Chunk176_component1_pos : compactSamplesD6Chunk176.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk176_component1_neg : compactSamplesD6Chunk176.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk176_component1 : compactSamplesD6Chunk176.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk176_component1_pos compactSamplesD6Chunk176_component1_neg

theorem compactSamplesD6Chunk176_component2_pos : compactSamplesD6Chunk176.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk176_component2_neg : compactSamplesD6Chunk176.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk176_component2 : compactSamplesD6Chunk176.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk176_component2_pos compactSamplesD6Chunk176_component2_neg

theorem compactSamplesD6Chunk176_component3_pos : compactSamplesD6Chunk176.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk176_component3_neg : compactSamplesD6Chunk176.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk176_component3 : compactSamplesD6Chunk176.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk176_component3_pos compactSamplesD6Chunk176_component3_neg

theorem compactSamplesD6Chunk176_checked : compactSamplesD6Chunk176.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk176_component0 compactSamplesD6Chunk176_component1 compactSamplesD6Chunk176_component2 compactSamplesD6Chunk176_component3

end Goldbach.DS6.Finite
