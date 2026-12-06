import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk165 : List (CompactSampleData 6) := [
  ⟨⟨![13181, 13727, 14624, 16962, 17539, 21167], 27⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7200000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![11885, 12313, 12694, 14825, 15253, 19430], 24⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7200000000⟩, ⟨7200000000, 7106666698⟩⟩⟩]

theorem compactSamplesD6Chunk165_component0_pos : compactSamplesD6Chunk165.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk165_component0_neg : compactSamplesD6Chunk165.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk165_component0 : compactSamplesD6Chunk165.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk165_component0_pos compactSamplesD6Chunk165_component0_neg

theorem compactSamplesD6Chunk165_component1_pos : compactSamplesD6Chunk165.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk165_component1_neg : compactSamplesD6Chunk165.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk165_component1 : compactSamplesD6Chunk165.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk165_component1_pos compactSamplesD6Chunk165_component1_neg

theorem compactSamplesD6Chunk165_component2_pos : compactSamplesD6Chunk165.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk165_component2_neg : compactSamplesD6Chunk165.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk165_component2 : compactSamplesD6Chunk165.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk165_component2_pos compactSamplesD6Chunk165_component2_neg

theorem compactSamplesD6Chunk165_component3_pos : compactSamplesD6Chunk165.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk165_component3_neg : compactSamplesD6Chunk165.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk165_component3 : compactSamplesD6Chunk165.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk165_component3_pos compactSamplesD6Chunk165_component3_neg

theorem compactSamplesD6Chunk165_checked : compactSamplesD6Chunk165.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk165_component0 compactSamplesD6Chunk165_component1 compactSamplesD6Chunk165_component2 compactSamplesD6Chunk165_component3

def compactSamplesD6Chunk166 : List (CompactSampleData 6) := [
  ⟨⟨![15024, 16081, 16478, 18568, 19739, 22110], 30⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7170000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![21432, 22256, 23056, 26513, 28490, 29453], 42⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7170000000⟩, ⟨7200000000, 7088888922⟩⟩⟩]

theorem compactSamplesD6Chunk166_component0_pos : compactSamplesD6Chunk166.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk166_component0_neg : compactSamplesD6Chunk166.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk166_component0 : compactSamplesD6Chunk166.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk166_component0_pos compactSamplesD6Chunk166_component0_neg

theorem compactSamplesD6Chunk166_component1_pos : compactSamplesD6Chunk166.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk166_component1_neg : compactSamplesD6Chunk166.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk166_component1 : compactSamplesD6Chunk166.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk166_component1_pos compactSamplesD6Chunk166_component1_neg

theorem compactSamplesD6Chunk166_component2_pos : compactSamplesD6Chunk166.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk166_component2_neg : compactSamplesD6Chunk166.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk166_component2 : compactSamplesD6Chunk166.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk166_component2_pos compactSamplesD6Chunk166_component2_neg

theorem compactSamplesD6Chunk166_component3_pos : compactSamplesD6Chunk166.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk166_component3_neg : compactSamplesD6Chunk166.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk166_component3 : compactSamplesD6Chunk166.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk166_component3_pos compactSamplesD6Chunk166_component3_neg

theorem compactSamplesD6Chunk166_checked : compactSamplesD6Chunk166.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk166_component0 compactSamplesD6Chunk166_component1 compactSamplesD6Chunk166_component2 compactSamplesD6Chunk166_component3

end Goldbach.DS6.Finite
