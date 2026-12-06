import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk069 : List (CompactSampleData 6) := [
  ⟨⟨![7660, 7970, 8846, 8986, 11406, 12732], 16⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![8588, 9060, 9936, 10104, 11822, 15290], 18⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

theorem compactSamplesD6Chunk069_component0_pos : compactSamplesD6Chunk069.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk069_component0_neg : compactSamplesD6Chunk069.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk069_component0 : compactSamplesD6Chunk069.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk069_component0_pos compactSamplesD6Chunk069_component0_neg

theorem compactSamplesD6Chunk069_component1_pos : compactSamplesD6Chunk069.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk069_component1_neg : compactSamplesD6Chunk069.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk069_component1 : compactSamplesD6Chunk069.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk069_component1_pos compactSamplesD6Chunk069_component1_neg

theorem compactSamplesD6Chunk069_component2_pos : compactSamplesD6Chunk069.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk069_component2_neg : compactSamplesD6Chunk069.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk069_component2 : compactSamplesD6Chunk069.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk069_component2_pos compactSamplesD6Chunk069_component2_neg

theorem compactSamplesD6Chunk069_component3_pos : compactSamplesD6Chunk069.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk069_component3_neg : compactSamplesD6Chunk069.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk069_component3 : compactSamplesD6Chunk069.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk069_component3_pos compactSamplesD6Chunk069_component3_neg

theorem compactSamplesD6Chunk069_checked : compactSamplesD6Chunk069.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk069_component0 compactSamplesD6Chunk069_component1 compactSamplesD6Chunk069_component2 compactSamplesD6Chunk069_component3

def compactSamplesD6Chunk070 : List (CompactSampleData 6) := [
  ⟨⟨![5765, 6385, 6582, 6750, 8746, 8972], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![5853, 6311, 6540, 6764, 8637, 9095], 12⟩, ⟨⟨9420000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

theorem compactSamplesD6Chunk070_component0_pos : compactSamplesD6Chunk070.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk070_component0_neg : compactSamplesD6Chunk070.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk070_component0 : compactSamplesD6Chunk070.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk070_component0_pos compactSamplesD6Chunk070_component0_neg

theorem compactSamplesD6Chunk070_component1_pos : compactSamplesD6Chunk070.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk070_component1_neg : compactSamplesD6Chunk070.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk070_component1 : compactSamplesD6Chunk070.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk070_component1_pos compactSamplesD6Chunk070_component1_neg

theorem compactSamplesD6Chunk070_component2_pos : compactSamplesD6Chunk070.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk070_component2_neg : compactSamplesD6Chunk070.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk070_component2 : compactSamplesD6Chunk070.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk070_component2_pos compactSamplesD6Chunk070_component2_neg

theorem compactSamplesD6Chunk070_component3_pos : compactSamplesD6Chunk070.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk070_component3_neg : compactSamplesD6Chunk070.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk070_component3 : compactSamplesD6Chunk070.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk070_component3_pos compactSamplesD6Chunk070_component3_neg

theorem compactSamplesD6Chunk070_checked : compactSamplesD6Chunk070.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk070_component0 compactSamplesD6Chunk070_component1 compactSamplesD6Chunk070_component2 compactSamplesD6Chunk070_component3

end Goldbach.DS6.Finite
