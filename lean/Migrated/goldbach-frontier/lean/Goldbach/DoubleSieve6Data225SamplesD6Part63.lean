import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk125 : List (CompactSampleData 6) := [
  ⟨⟨![4268, 4291, 5048, 5576, 5622, 7595], 9⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7120000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![10791, 11008, 12006, 13017, 13160, 19218], 22⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7120000000⟩, ⟨7200000000, 7106666698⟩⟩⟩]

theorem compactSamplesD6Chunk125_component0_pos : compactSamplesD6Chunk125.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk125_component0_neg : compactSamplesD6Chunk125.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk125_component0 : compactSamplesD6Chunk125.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk125_component0_pos compactSamplesD6Chunk125_component0_neg

theorem compactSamplesD6Chunk125_component1_pos : compactSamplesD6Chunk125.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk125_component1_neg : compactSamplesD6Chunk125.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk125_component1 : compactSamplesD6Chunk125.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk125_component1_pos compactSamplesD6Chunk125_component1_neg

theorem compactSamplesD6Chunk125_component2_pos : compactSamplesD6Chunk125.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk125_component2_neg : compactSamplesD6Chunk125.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk125_component2 : compactSamplesD6Chunk125.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk125_component2_pos compactSamplesD6Chunk125_component2_neg

theorem compactSamplesD6Chunk125_component3_pos : compactSamplesD6Chunk125.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk125_component3_neg : compactSamplesD6Chunk125.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk125_component3 : compactSamplesD6Chunk125.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk125_component3_pos compactSamplesD6Chunk125_component3_neg

theorem compactSamplesD6Chunk125_checked : compactSamplesD6Chunk125.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk125_component0 compactSamplesD6Chunk125_component1 compactSamplesD6Chunk125_component2 compactSamplesD6Chunk125_component3

def compactSamplesD6Chunk126 : List (CompactSampleData 6) := [
  ⟨⟨![6133, 6253, 6550, 6875, 6935, 10454], 12⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7090000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![2821, 3006, 3080, 3470, 3729, 5494], 6⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7098809554⟩⟩⟩]

theorem compactSamplesD6Chunk126_component0_pos : compactSamplesD6Chunk126.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk126_component0_neg : compactSamplesD6Chunk126.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk126_component0 : compactSamplesD6Chunk126.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk126_component0_pos compactSamplesD6Chunk126_component0_neg

theorem compactSamplesD6Chunk126_component1_pos : compactSamplesD6Chunk126.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk126_component1_neg : compactSamplesD6Chunk126.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk126_component1 : compactSamplesD6Chunk126.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk126_component1_pos compactSamplesD6Chunk126_component1_neg

theorem compactSamplesD6Chunk126_component2_pos : compactSamplesD6Chunk126.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk126_component2_neg : compactSamplesD6Chunk126.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk126_component2 : compactSamplesD6Chunk126.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk126_component2_pos compactSamplesD6Chunk126_component2_neg

theorem compactSamplesD6Chunk126_component3_pos : compactSamplesD6Chunk126.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk126_component3_neg : compactSamplesD6Chunk126.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk126_component3 : compactSamplesD6Chunk126.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk126_component3_pos compactSamplesD6Chunk126_component3_neg

theorem compactSamplesD6Chunk126_checked : compactSamplesD6Chunk126.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk126_component0 compactSamplesD6Chunk126_component1 compactSamplesD6Chunk126_component2 compactSamplesD6Chunk126_component3

end Goldbach.DS6.Finite
