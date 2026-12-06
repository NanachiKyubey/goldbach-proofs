import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk167 : List (CompactSampleData 6) := [
  ⟨⟨![14754, 15390, 15968, 17743, 18802, 21743], 29⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7170000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![15467, 15990, 16348, 17990, 18826, 23379], 30⟩, ⟨⟨7100000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7170000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk167_component0_pos : compactSamplesD6Chunk167.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk167_component0_neg : compactSamplesD6Chunk167.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk167_component0 : compactSamplesD6Chunk167.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk167_component0_pos compactSamplesD6Chunk167_component0_neg

theorem compactSamplesD6Chunk167_component1_pos : compactSamplesD6Chunk167.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk167_component1_neg : compactSamplesD6Chunk167.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk167_component1 : compactSamplesD6Chunk167.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk167_component1_pos compactSamplesD6Chunk167_component1_neg

theorem compactSamplesD6Chunk167_component2_pos : compactSamplesD6Chunk167.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk167_component2_neg : compactSamplesD6Chunk167.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk167_component2 : compactSamplesD6Chunk167.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk167_component2_pos compactSamplesD6Chunk167_component2_neg

theorem compactSamplesD6Chunk167_component3_pos : compactSamplesD6Chunk167.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk167_component3_neg : compactSamplesD6Chunk167.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk167_component3 : compactSamplesD6Chunk167.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk167_component3_pos compactSamplesD6Chunk167_component3_neg

theorem compactSamplesD6Chunk167_checked : compactSamplesD6Chunk167.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk167_component0 compactSamplesD6Chunk167_component1 compactSamplesD6Chunk167_component2 compactSamplesD6Chunk167_component3

def compactSamplesD6Chunk168 : List (CompactSampleData 6) := [
  ⟨⟨![6652, 7246, 7302, 7784, 8880, 8936], 13⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![12666, 13842, 14010, 15341, 16511, 17630], 25⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7180000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

theorem compactSamplesD6Chunk168_component0_pos : compactSamplesD6Chunk168.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk168_component0_neg : compactSamplesD6Chunk168.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk168_component0 : compactSamplesD6Chunk168.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk168_component0_pos compactSamplesD6Chunk168_component0_neg

theorem compactSamplesD6Chunk168_component1_pos : compactSamplesD6Chunk168.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk168_component1_neg : compactSamplesD6Chunk168.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk168_component1 : compactSamplesD6Chunk168.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk168_component1_pos compactSamplesD6Chunk168_component1_neg

theorem compactSamplesD6Chunk168_component2_pos : compactSamplesD6Chunk168.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk168_component2_neg : compactSamplesD6Chunk168.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk168_component2 : compactSamplesD6Chunk168.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk168_component2_pos compactSamplesD6Chunk168_component2_neg

theorem compactSamplesD6Chunk168_component3_pos : compactSamplesD6Chunk168.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk168_component3_neg : compactSamplesD6Chunk168.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk168_component3 : compactSamplesD6Chunk168.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk168_component3_pos compactSamplesD6Chunk168_component3_neg

theorem compactSamplesD6Chunk168_checked : compactSamplesD6Chunk168.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk168_component0 compactSamplesD6Chunk168_component1 compactSamplesD6Chunk168_component2 compactSamplesD6Chunk168_component3

end Goldbach.DS6.Finite
