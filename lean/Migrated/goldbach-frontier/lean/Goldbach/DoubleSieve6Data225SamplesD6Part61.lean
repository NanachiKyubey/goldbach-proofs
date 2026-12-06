import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk121 : List (CompactSampleData 6) := [
  ⟨⟨![6249, 6295, 6318, 6838, 6884, 10616], 12⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7050000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![2895, 2969, 3117, 3470, 3618, 5531], 6⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7120000000⟩, ⟨7200000000, 7102738126⟩⟩⟩]

theorem compactSamplesD6Chunk121_component0_pos : compactSamplesD6Chunk121.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk121_component0_neg : compactSamplesD6Chunk121.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk121_component0 : compactSamplesD6Chunk121.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk121_component0_pos compactSamplesD6Chunk121_component0_neg

theorem compactSamplesD6Chunk121_component1_pos : compactSamplesD6Chunk121.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk121_component1_neg : compactSamplesD6Chunk121.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk121_component1 : compactSamplesD6Chunk121.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk121_component1_pos compactSamplesD6Chunk121_component1_neg

theorem compactSamplesD6Chunk121_component2_pos : compactSamplesD6Chunk121.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk121_component2_neg : compactSamplesD6Chunk121.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk121_component2 : compactSamplesD6Chunk121.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk121_component2_pos compactSamplesD6Chunk121_component2_neg

theorem compactSamplesD6Chunk121_component3_pos : compactSamplesD6Chunk121.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk121_component3_neg : compactSamplesD6Chunk121.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk121_component3 : compactSamplesD6Chunk121.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk121_component3_pos compactSamplesD6Chunk121_component3_neg

theorem compactSamplesD6Chunk121_checked : compactSamplesD6Chunk121.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk121_component0 compactSamplesD6Chunk121_component1 compactSamplesD6Chunk121_component2 compactSamplesD6Chunk121_component3

def compactSamplesD6Chunk122 : List (CompactSampleData 6) := [
  ⟨⟨![7089, 7209, 7329, 8044, 8187, 12542], 14⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7100000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![5196, 5242, 5288, 5706, 5775, 8793], 10⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7070000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk122_component0_pos : compactSamplesD6Chunk122.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk122_component0_neg : compactSamplesD6Chunk122.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk122_component0 : compactSamplesD6Chunk122.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk122_component0_pos compactSamplesD6Chunk122_component0_neg

theorem compactSamplesD6Chunk122_component1_pos : compactSamplesD6Chunk122.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk122_component1_neg : compactSamplesD6Chunk122.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk122_component1 : compactSamplesD6Chunk122.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk122_component1_pos compactSamplesD6Chunk122_component1_neg

theorem compactSamplesD6Chunk122_component2_pos : compactSamplesD6Chunk122.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk122_component2_neg : compactSamplesD6Chunk122.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk122_component2 : compactSamplesD6Chunk122.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk122_component2_pos compactSamplesD6Chunk122_component2_neg

theorem compactSamplesD6Chunk122_component3_pos : compactSamplesD6Chunk122.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk122_component3_neg : compactSamplesD6Chunk122.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk122_component3 : compactSamplesD6Chunk122.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk122_component3_pos compactSamplesD6Chunk122_component3_neg

theorem compactSamplesD6Chunk122_checked : compactSamplesD6Chunk122.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk122_component0 compactSamplesD6Chunk122_component1 compactSamplesD6Chunk122_component2 compactSamplesD6Chunk122_component3

end Goldbach.DS6.Finite
