import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk181 : List (CompactSampleData 6) := [
  ⟨⟨![4788, 4825, 4899, 5734, 5882, 9872], 10⟩, ⟨⟨7240000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7204071430, 7083095272⟩⟩⟩,
  ⟨⟨![4287, 4324, 4435, 5168, 5427, 8759], 9⟩, ⟨⟨7240000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7160000000⟩, ⟨7204071430, 7073174640⟩⟩⟩]

theorem compactSamplesD6Chunk181_component0_pos : compactSamplesD6Chunk181.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk181_component0_neg : compactSamplesD6Chunk181.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk181_component0 : compactSamplesD6Chunk181.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk181_component0_pos compactSamplesD6Chunk181_component0_neg

theorem compactSamplesD6Chunk181_component1_pos : compactSamplesD6Chunk181.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk181_component1_neg : compactSamplesD6Chunk181.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk181_component1 : compactSamplesD6Chunk181.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk181_component1_pos compactSamplesD6Chunk181_component1_neg

theorem compactSamplesD6Chunk181_component2_pos : compactSamplesD6Chunk181.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk181_component2_neg : compactSamplesD6Chunk181.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk181_component2 : compactSamplesD6Chunk181.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk181_component2_pos compactSamplesD6Chunk181_component2_neg

theorem compactSamplesD6Chunk181_component3_pos : compactSamplesD6Chunk181.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk181_component3_neg : compactSamplesD6Chunk181.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk181_component3 : compactSamplesD6Chunk181.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk181_component3_pos compactSamplesD6Chunk181_component3_neg

theorem compactSamplesD6Chunk181_checked : compactSamplesD6Chunk181.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk181_component0 compactSamplesD6Chunk181_component1 compactSamplesD6Chunk181_component2 compactSamplesD6Chunk181_component3

def compactSamplesD6Chunk182 : List (CompactSampleData 6) := [
  ⟨⟨![5289, 5326, 5363, 6300, 6707, 10615], 11⟩, ⟨⟨7240000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7204071430, 7068214324⟩⟩⟩,
  ⟨⟨![3786, 3823, 3897, 4602, 4676, 8016], 8⟩, ⟨⟨7260000000, 7320000000⟩, ⟨7555555556, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7204444446, 7083095272⟩⟩⟩]

theorem compactSamplesD6Chunk182_component0_pos : compactSamplesD6Chunk182.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk182_component0_neg : compactSamplesD6Chunk182.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk182_component0 : compactSamplesD6Chunk182.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk182_component0_pos compactSamplesD6Chunk182_component0_neg

theorem compactSamplesD6Chunk182_component1_pos : compactSamplesD6Chunk182.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk182_component1_neg : compactSamplesD6Chunk182.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk182_component1 : compactSamplesD6Chunk182.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk182_component1_pos compactSamplesD6Chunk182_component1_neg

theorem compactSamplesD6Chunk182_component2_pos : compactSamplesD6Chunk182.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk182_component2_neg : compactSamplesD6Chunk182.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk182_component2 : compactSamplesD6Chunk182.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk182_component2_pos compactSamplesD6Chunk182_component2_neg

theorem compactSamplesD6Chunk182_component3_pos : compactSamplesD6Chunk182.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk182_component3_neg : compactSamplesD6Chunk182.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk182_component3 : compactSamplesD6Chunk182.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk182_component3_pos compactSamplesD6Chunk182_component3_neg

theorem compactSamplesD6Chunk182_checked : compactSamplesD6Chunk182.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk182_component0 compactSamplesD6Chunk182_component1 compactSamplesD6Chunk182_component2 compactSamplesD6Chunk182_component3

end Goldbach.DS6.Finite
