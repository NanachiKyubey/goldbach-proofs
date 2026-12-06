import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk185 : List (CompactSampleData 6) := [
  ⟨⟨![5790, 5827, 6012, 6866, 7310, 11395], 12⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![3860, 3934, 4119, 4602, 4787, 7498], 8⟩, ⟨⟨7200000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7120000000⟩, ⟨7203698414, 7058293692⟩⟩⟩]

theorem compactSamplesD6Chunk185_component0_pos : compactSamplesD6Chunk185.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk185_component0_neg : compactSamplesD6Chunk185.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk185_component0 : compactSamplesD6Chunk185.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk185_component0_pos compactSamplesD6Chunk185_component0_neg

theorem compactSamplesD6Chunk185_component1_pos : compactSamplesD6Chunk185.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk185_component1_neg : compactSamplesD6Chunk185.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk185_component1 : compactSamplesD6Chunk185.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk185_component1_pos compactSamplesD6Chunk185_component1_neg

theorem compactSamplesD6Chunk185_component2_pos : compactSamplesD6Chunk185.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk185_component2_neg : compactSamplesD6Chunk185.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk185_component2 : compactSamplesD6Chunk185.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk185_component2_pos compactSamplesD6Chunk185_component2_neg

theorem compactSamplesD6Chunk185_component3_pos : compactSamplesD6Chunk185.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk185_component3_neg : compactSamplesD6Chunk185.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk185_component3 : compactSamplesD6Chunk185.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk185_component3_pos compactSamplesD6Chunk185_component3_neg

theorem compactSamplesD6Chunk185_checked : compactSamplesD6Chunk185.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk185_component0 compactSamplesD6Chunk185_component1 compactSamplesD6Chunk185_component2 compactSamplesD6Chunk185_component3

def compactSamplesD6Chunk186 : List (CompactSampleData 6) := [
  ⟨⟨![3285, 3322, 3507, 4036, 4295, 6755], 7⟩, ⟨⟨7220000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7204071430, 7073174640⟩⟩⟩,
  ⟨⟨![4287, 4324, 4435, 5168, 5575, 8611], 9⟩, ⟨⟨7220000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7204071430, 7068214324⟩⟩⟩]

theorem compactSamplesD6Chunk186_component0_pos : compactSamplesD6Chunk186.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk186_component0_neg : compactSamplesD6Chunk186.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk186_component0 : compactSamplesD6Chunk186.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk186_component0_pos compactSamplesD6Chunk186_component0_neg

theorem compactSamplesD6Chunk186_component1_pos : compactSamplesD6Chunk186.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk186_component1_neg : compactSamplesD6Chunk186.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk186_component1 : compactSamplesD6Chunk186.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk186_component1_pos compactSamplesD6Chunk186_component1_neg

theorem compactSamplesD6Chunk186_component2_pos : compactSamplesD6Chunk186.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk186_component2_neg : compactSamplesD6Chunk186.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk186_component2 : compactSamplesD6Chunk186.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk186_component2_pos compactSamplesD6Chunk186_component2_neg

theorem compactSamplesD6Chunk186_component3_pos : compactSamplesD6Chunk186.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk186_component3_neg : compactSamplesD6Chunk186.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk186_component3 : compactSamplesD6Chunk186.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk186_component3_pos compactSamplesD6Chunk186_component3_neg

theorem compactSamplesD6Chunk186_checked : compactSamplesD6Chunk186.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk186_component0 compactSamplesD6Chunk186_component1 compactSamplesD6Chunk186_component2 compactSamplesD6Chunk186_component3

end Goldbach.DS6.Finite
