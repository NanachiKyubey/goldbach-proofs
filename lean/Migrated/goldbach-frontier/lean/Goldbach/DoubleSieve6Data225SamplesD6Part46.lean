import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk091 : List (CompactSampleData 6) := [
  ⟨⟨![5614, 6249, 6295, 6318, 6838, 11886], 12⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9510000000⟩, ⟨9602960318, 9417103232⟩⟩⟩,
  ⟨⟨![5637, 6226, 6272, 6295, 6838, 11932], 12⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9602960318, 9421547676⟩⟩⟩]

theorem compactSamplesD6Chunk091_component0_pos : compactSamplesD6Chunk091.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk091_component0_neg : compactSamplesD6Chunk091.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk091_component0 : compactSamplesD6Chunk091.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk091_component0_pos compactSamplesD6Chunk091_component0_neg

theorem compactSamplesD6Chunk091_component1_pos : compactSamplesD6Chunk091.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk091_component1_neg : compactSamplesD6Chunk091.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk091_component1 : compactSamplesD6Chunk091.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk091_component1_pos compactSamplesD6Chunk091_component1_neg

theorem compactSamplesD6Chunk091_component2_pos : compactSamplesD6Chunk091.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk091_component2_neg : compactSamplesD6Chunk091.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk091_component2 : compactSamplesD6Chunk091.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk091_component2_pos compactSamplesD6Chunk091_component2_neg

theorem compactSamplesD6Chunk091_component3_pos : compactSamplesD6Chunk091.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk091_component3_neg : compactSamplesD6Chunk091.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk091_component3 : compactSamplesD6Chunk091.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk091_component3_pos compactSamplesD6Chunk091_component3_neg

theorem compactSamplesD6Chunk091_checked : compactSamplesD6Chunk091.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk091_component0 compactSamplesD6Chunk091_component1 compactSamplesD6Chunk091_component2 compactSamplesD6Chunk091_component3

def compactSamplesD6Chunk092 : List (CompactSampleData 6) := [
  ⟨⟨![4709, 5196, 5242, 5288, 5706, 9859], 10⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9490000000⟩, ⟨9602960318, 9427698472⟩⟩⟩,
  ⟨⟨![9214, 9664, 9728, 10080, 10818, 18896], 19⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9520000000⟩, ⟨9602960318, 9432142916⟩⟩⟩]

theorem compactSamplesD6Chunk092_component0_pos : compactSamplesD6Chunk092.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk092_component0_neg : compactSamplesD6Chunk092.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk092_component0 : compactSamplesD6Chunk092.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk092_component0_pos compactSamplesD6Chunk092_component0_neg

theorem compactSamplesD6Chunk092_component1_pos : compactSamplesD6Chunk092.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk092_component1_neg : compactSamplesD6Chunk092.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk092_component1 : compactSamplesD6Chunk092.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk092_component1_pos compactSamplesD6Chunk092_component1_neg

theorem compactSamplesD6Chunk092_component2_pos : compactSamplesD6Chunk092.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk092_component2_neg : compactSamplesD6Chunk092.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk092_component2 : compactSamplesD6Chunk092.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk092_component2_pos compactSamplesD6Chunk092_component2_neg

theorem compactSamplesD6Chunk092_component3_pos : compactSamplesD6Chunk092.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk092_component3_neg : compactSamplesD6Chunk092.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk092_component3 : compactSamplesD6Chunk092.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk092_component3_pos compactSamplesD6Chunk092_component3_neg

theorem compactSamplesD6Chunk092_checked : compactSamplesD6Chunk092.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk092_component0 compactSamplesD6Chunk092_component1 compactSamplesD6Chunk092_component2 compactSamplesD6Chunk092_component3

end Goldbach.DS6.Finite
