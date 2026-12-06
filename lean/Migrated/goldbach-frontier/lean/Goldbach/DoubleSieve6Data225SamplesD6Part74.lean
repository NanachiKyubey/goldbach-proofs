import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk147 : List (CompactSampleData 6) := [
  ⟨⟨![9362, 9454, 9500, 10280, 11565, 14639], 18⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7110000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![3786, 3860, 3934, 4602, 5975, 6643], 8⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7546666666, 7599999972⟩, ⟨7206666666, 7200000000⟩, ⟨7204444444, 7085992094⟩⟩⟩]

theorem compactSamplesD6Chunk147_component0_pos : compactSamplesD6Chunk147.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk147_component0_neg : compactSamplesD6Chunk147.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk147_component0 : compactSamplesD6Chunk147.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk147_component0_pos compactSamplesD6Chunk147_component0_neg

theorem compactSamplesD6Chunk147_component1_pos : compactSamplesD6Chunk147.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk147_component1_neg : compactSamplesD6Chunk147.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk147_component1 : compactSamplesD6Chunk147.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk147_component1_pos compactSamplesD6Chunk147_component1_neg

theorem compactSamplesD6Chunk147_component2_pos : compactSamplesD6Chunk147.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk147_component2_neg : compactSamplesD6Chunk147.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk147_component2 : compactSamplesD6Chunk147.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk147_component2_pos compactSamplesD6Chunk147_component2_neg

theorem compactSamplesD6Chunk147_component3_pos : compactSamplesD6Chunk147.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk147_component3_neg : compactSamplesD6Chunk147.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk147_component3 : compactSamplesD6Chunk147.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk147_component3_pos compactSamplesD6Chunk147_component3_neg

theorem compactSamplesD6Chunk147_checked : compactSamplesD6Chunk147.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk147_component0 compactSamplesD6Chunk147_component1 compactSamplesD6Chunk147_component2 compactSamplesD6Chunk147_component3

def compactSamplesD6Chunk148 : List (CompactSampleData 6) := [
  ⟨⟨![6644, 6718, 6866, 8072, 10767, 11333], 14⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7546666666, 7599999972⟩, ⟨7200000000, 7200000000⟩, ⟨7204444444, 7081547650⟩⟩⟩,
  ⟨⟨![3786, 3823, 3971, 4602, 5901, 6717], 8⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7546666666, 7599999972⟩, ⟨7213333332, 7200000000⟩, ⟨7204444444, 7090436538⟩⟩⟩]

theorem compactSamplesD6Chunk148_component0_pos : compactSamplesD6Chunk148.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk148_component0_neg : compactSamplesD6Chunk148.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk148_component0 : compactSamplesD6Chunk148.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk148_component0_pos compactSamplesD6Chunk148_component0_neg

theorem compactSamplesD6Chunk148_component1_pos : compactSamplesD6Chunk148.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk148_component1_neg : compactSamplesD6Chunk148.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk148_component1 : compactSamplesD6Chunk148.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk148_component1_pos compactSamplesD6Chunk148_component1_neg

theorem compactSamplesD6Chunk148_component2_pos : compactSamplesD6Chunk148.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk148_component2_neg : compactSamplesD6Chunk148.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk148_component2 : compactSamplesD6Chunk148.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk148_component2_pos compactSamplesD6Chunk148_component2_neg

theorem compactSamplesD6Chunk148_component3_pos : compactSamplesD6Chunk148.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk148_component3_neg : compactSamplesD6Chunk148.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk148_component3 : compactSamplesD6Chunk148.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk148_component3_pos compactSamplesD6Chunk148_component3_neg

theorem compactSamplesD6Chunk148_checked : compactSamplesD6Chunk148.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk148_component0 compactSamplesD6Chunk148_component1 compactSamplesD6Chunk148_component2 compactSamplesD6Chunk148_component3

end Goldbach.DS6.Finite
