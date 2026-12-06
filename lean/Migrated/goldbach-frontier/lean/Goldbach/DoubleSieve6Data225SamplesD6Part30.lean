import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk059 : List (CompactSampleData 6) := [
  ⟨⟨![13654, 14080, 14404, 15184, 19153, 24325], 28⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![9868, 10192, 10678, 10976, 13279, 17007], 20⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9540000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

theorem compactSamplesD6Chunk059_component0_pos : compactSamplesD6Chunk059.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk059_component0_neg : compactSamplesD6Chunk059.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk059_component0 : compactSamplesD6Chunk059.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk059_component0_pos compactSamplesD6Chunk059_component0_neg

theorem compactSamplesD6Chunk059_component1_pos : compactSamplesD6Chunk059.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk059_component1_neg : compactSamplesD6Chunk059.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk059_component1 : compactSamplesD6Chunk059.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk059_component1_pos compactSamplesD6Chunk059_component1_neg

theorem compactSamplesD6Chunk059_component2_pos : compactSamplesD6Chunk059.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk059_component2_neg : compactSamplesD6Chunk059.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk059_component2 : compactSamplesD6Chunk059.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk059_component2_pos compactSamplesD6Chunk059_component2_neg

theorem compactSamplesD6Chunk059_component3_pos : compactSamplesD6Chunk059.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk059_component3_neg : compactSamplesD6Chunk059.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk059_component3 : compactSamplesD6Chunk059.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk059_component3_pos compactSamplesD6Chunk059_component3_neg

theorem compactSamplesD6Chunk059_checked : compactSamplesD6Chunk059.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk059_component0 compactSamplesD6Chunk059_component1 compactSamplesD6Chunk059_component2 compactSamplesD6Chunk059_component3

def compactSamplesD6Chunk060 : List (CompactSampleData 6) := [
  ⟨⟨![8344, 9011, 9087, 9450, 12578, 12730], 17⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![10965, 11544, 11680, 12294, 16069, 16648], 22⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9510000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

theorem compactSamplesD6Chunk060_component0_pos : compactSamplesD6Chunk060.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk060_component0_neg : compactSamplesD6Chunk060.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk060_component0 : compactSamplesD6Chunk060.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk060_component0_pos compactSamplesD6Chunk060_component0_neg

theorem compactSamplesD6Chunk060_component1_pos : compactSamplesD6Chunk060.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk060_component1_neg : compactSamplesD6Chunk060.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk060_component1 : compactSamplesD6Chunk060.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk060_component1_pos compactSamplesD6Chunk060_component1_neg

theorem compactSamplesD6Chunk060_component2_pos : compactSamplesD6Chunk060.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk060_component2_neg : compactSamplesD6Chunk060.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk060_component2 : compactSamplesD6Chunk060.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk060_component2_pos compactSamplesD6Chunk060_component2_neg

theorem compactSamplesD6Chunk060_component3_pos : compactSamplesD6Chunk060.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk060_component3_neg : compactSamplesD6Chunk060.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk060_component3 : compactSamplesD6Chunk060.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk060_component3_pos compactSamplesD6Chunk060_component3_neg

theorem compactSamplesD6Chunk060_checked : compactSamplesD6Chunk060.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk060_component0 compactSamplesD6Chunk060_component1 compactSamplesD6Chunk060_component2 compactSamplesD6Chunk060_component3

end Goldbach.DS6.Finite
