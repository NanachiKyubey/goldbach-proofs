import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk061 : List (CompactSampleData 6) := [
  ⟨⟨![12175, 12426, 12622, 13440, 17743, 17994], 24⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![8105, 8313, 8521, 8884, 11499, 12278], 16⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

theorem compactSamplesD6Chunk061_component0_pos : compactSamplesD6Chunk061.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk061_component0_neg : compactSamplesD6Chunk061.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk061_component0 : compactSamplesD6Chunk061.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk061_component0_pos compactSamplesD6Chunk061_component0_neg

theorem compactSamplesD6Chunk061_component1_pos : compactSamplesD6Chunk061.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk061_component1_neg : compactSamplesD6Chunk061.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk061_component1 : compactSamplesD6Chunk061.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk061_component1_pos compactSamplesD6Chunk061_component1_neg

theorem compactSamplesD6Chunk061_component2_pos : compactSamplesD6Chunk061.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk061_component2_neg : compactSamplesD6Chunk061.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk061_component2 : compactSamplesD6Chunk061.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk061_component2_pos compactSamplesD6Chunk061_component2_neg

theorem compactSamplesD6Chunk061_component3_pos : compactSamplesD6Chunk061.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk061_component3_neg : compactSamplesD6Chunk061.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk061_component3 : compactSamplesD6Chunk061.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk061_component3_pos compactSamplesD6Chunk061_component3_neg

theorem compactSamplesD6Chunk061_checked : compactSamplesD6Chunk061.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk061_component0 compactSamplesD6Chunk061_component1 compactSamplesD6Chunk061_component2 compactSamplesD6Chunk061_component3

def compactSamplesD6Chunk062 : List (CompactSampleData 6) := [
  ⟨⟨![13162, 13578, 13786, 14400, 17078, 21596], 26⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![6553, 6942, 6995, 7172, 9516, 9622], 13⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk062_component0_pos : compactSamplesD6Chunk062.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk062_component0_neg : compactSamplesD6Chunk062.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk062_component0 : compactSamplesD6Chunk062.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk062_component0_pos compactSamplesD6Chunk062_component0_neg

theorem compactSamplesD6Chunk062_component1_pos : compactSamplesD6Chunk062.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk062_component1_neg : compactSamplesD6Chunk062.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk062_component1 : compactSamplesD6Chunk062.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk062_component1_pos compactSamplesD6Chunk062_component1_neg

theorem compactSamplesD6Chunk062_component2_pos : compactSamplesD6Chunk062.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk062_component2_neg : compactSamplesD6Chunk062.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk062_component2 : compactSamplesD6Chunk062.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk062_component2_pos compactSamplesD6Chunk062_component2_neg

theorem compactSamplesD6Chunk062_component3_pos : compactSamplesD6Chunk062.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk062_component3_neg : compactSamplesD6Chunk062.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk062_component3 : compactSamplesD6Chunk062.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk062_component3_pos compactSamplesD6Chunk062_component3_neg

theorem compactSamplesD6Chunk062_checked : compactSamplesD6Chunk062.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk062_component0 compactSamplesD6Chunk062_component1 compactSamplesD6Chunk062_component2 compactSamplesD6Chunk062_component3

end Goldbach.DS6.Finite
