import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk177 : List (CompactSampleData 6) := [
  ⟨⟨![3823, 3934, 4082, 4602, 4713, 7646], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![5790, 5827, 6012, 6866, 7125, 11580], 12⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7073174640⟩⟩⟩]

theorem compactSamplesD6Chunk177_component0_pos : compactSamplesD6Chunk177.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk177_component0_neg : compactSamplesD6Chunk177.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk177_component0 : compactSamplesD6Chunk177.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk177_component0_pos compactSamplesD6Chunk177_component0_neg

theorem compactSamplesD6Chunk177_component1_pos : compactSamplesD6Chunk177.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk177_component1_neg : compactSamplesD6Chunk177.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk177_component1 : compactSamplesD6Chunk177.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk177_component1_pos compactSamplesD6Chunk177_component1_neg

theorem compactSamplesD6Chunk177_component2_pos : compactSamplesD6Chunk177.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk177_component2_neg : compactSamplesD6Chunk177.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk177_component2 : compactSamplesD6Chunk177.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk177_component2_pos compactSamplesD6Chunk177_component2_neg

theorem compactSamplesD6Chunk177_component3_pos : compactSamplesD6Chunk177.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk177_component3_neg : compactSamplesD6Chunk177.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk177_component3 : compactSamplesD6Chunk177.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk177_component3_pos compactSamplesD6Chunk177_component3_neg

theorem compactSamplesD6Chunk177_checked : compactSamplesD6Chunk177.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk177_component0 compactSamplesD6Chunk177_component1 compactSamplesD6Chunk177_component2 compactSamplesD6Chunk177_component3

def compactSamplesD6Chunk178 : List (CompactSampleData 6) := [
  ⟨⟨![3860, 3934, 4119, 4602, 4676, 7609], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7120000000⟩, ⟨7203698414, 7063254008⟩⟩⟩,
  ⟨⟨![3860, 3971, 4045, 4602, 4750, 7572], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7120000000⟩, ⟨7203698414, 7063254008⟩⟩⟩]

theorem compactSamplesD6Chunk178_component0_pos : compactSamplesD6Chunk178.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk178_component0_neg : compactSamplesD6Chunk178.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk178_component0 : compactSamplesD6Chunk178.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk178_component0_pos compactSamplesD6Chunk178_component0_neg

theorem compactSamplesD6Chunk178_component1_pos : compactSamplesD6Chunk178.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk178_component1_neg : compactSamplesD6Chunk178.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk178_component1 : compactSamplesD6Chunk178.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk178_component1_pos compactSamplesD6Chunk178_component1_neg

theorem compactSamplesD6Chunk178_component2_pos : compactSamplesD6Chunk178.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk178_component2_neg : compactSamplesD6Chunk178.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk178_component2 : compactSamplesD6Chunk178.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk178_component2_pos compactSamplesD6Chunk178_component2_neg

theorem compactSamplesD6Chunk178_component3_pos : compactSamplesD6Chunk178.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk178_component3_neg : compactSamplesD6Chunk178.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk178_component3 : compactSamplesD6Chunk178.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk178_component3_pos compactSamplesD6Chunk178_component3_neg

theorem compactSamplesD6Chunk178_checked : compactSamplesD6Chunk178.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk178_component0 compactSamplesD6Chunk178_component1 compactSamplesD6Chunk178_component2 compactSamplesD6Chunk178_component3

end Goldbach.DS6.Finite
