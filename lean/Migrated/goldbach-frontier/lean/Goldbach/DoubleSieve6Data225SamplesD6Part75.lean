import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk149 : List (CompactSampleData 6) := [
  ⟨⟨![6644, 6718, 6866, 8072, 9685, 12415], 14⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7546666666, 7599999972⟩, ⟨7219999998, 7200000000⟩, ⟨7204444444, 7094880982⟩⟩⟩,
  ⟨⟨![5628, 6193, 6550, 6875, 8917, 9037], 12⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7098293682⟩⟩⟩]

theorem compactSamplesD6Chunk149_component0_pos : compactSamplesD6Chunk149.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk149_component0_neg : compactSamplesD6Chunk149.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk149_component0 : compactSamplesD6Chunk149.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk149_component0_pos compactSamplesD6Chunk149_component0_neg

theorem compactSamplesD6Chunk149_component1_pos : compactSamplesD6Chunk149.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk149_component1_neg : compactSamplesD6Chunk149.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk149_component1 : compactSamplesD6Chunk149.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk149_component1_pos compactSamplesD6Chunk149_component1_neg

theorem compactSamplesD6Chunk149_component2_pos : compactSamplesD6Chunk149.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk149_component2_neg : compactSamplesD6Chunk149.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk149_component2 : compactSamplesD6Chunk149.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk149_component2_pos compactSamplesD6Chunk149_component2_neg

theorem compactSamplesD6Chunk149_component3_pos : compactSamplesD6Chunk149.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk149_component3_neg : compactSamplesD6Chunk149.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk149_component3 : compactSamplesD6Chunk149.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk149_component3_pos compactSamplesD6Chunk149_component3_neg

theorem compactSamplesD6Chunk149_checked : compactSamplesD6Chunk149.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk149_component0 compactSamplesD6Chunk149_component1 compactSamplesD6Chunk149_component2 compactSamplesD6Chunk149_component3

def compactSamplesD6Chunk150 : List (CompactSampleData 6) := [
  ⟨⟨![7057, 7548, 8090, 8721, 11028, 11556], 15⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7206666666, 7180000000⟩, ⟨7200000000, 7093849238⟩⟩⟩,
  ⟨⟨![7558, 7827, 8554, 9435, 11960, 12266], 16⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7200000000, 7180000000⟩, ⟨7200000000, 7089404794⟩⟩⟩]

theorem compactSamplesD6Chunk150_component0_pos : compactSamplesD6Chunk150.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk150_component0_neg : compactSamplesD6Chunk150.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk150_component0 : compactSamplesD6Chunk150.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk150_component0_pos compactSamplesD6Chunk150_component0_neg

theorem compactSamplesD6Chunk150_component1_pos : compactSamplesD6Chunk150.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk150_component1_neg : compactSamplesD6Chunk150.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk150_component1 : compactSamplesD6Chunk150.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk150_component1_pos compactSamplesD6Chunk150_component1_neg

theorem compactSamplesD6Chunk150_component2_pos : compactSamplesD6Chunk150.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk150_component2_neg : compactSamplesD6Chunk150.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk150_component2 : compactSamplesD6Chunk150.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk150_component2_pos compactSamplesD6Chunk150_component2_neg

theorem compactSamplesD6Chunk150_component3_pos : compactSamplesD6Chunk150.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk150_component3_neg : compactSamplesD6Chunk150.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk150_component3 : compactSamplesD6Chunk150.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk150_component3_pos compactSamplesD6Chunk150_component3_neg

theorem compactSamplesD6Chunk150_checked : compactSamplesD6Chunk150.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk150_component0 compactSamplesD6Chunk150_component1 compactSamplesD6Chunk150_component2 compactSamplesD6Chunk150_component3

end Goldbach.DS6.Finite
