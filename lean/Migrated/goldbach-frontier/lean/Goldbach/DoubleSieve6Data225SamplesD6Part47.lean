import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk093 : List (CompactSampleData 6) := [
  ⟨⟨![4980, 4989, 5007, 5353, 5678, 9993], 10⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9602960318, 9421547676⟩⟩⟩,
  ⟨⟨![9228, 9682, 10071, 10103, 10818, 18498], 19⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9470000000⟩, ⟨9602960318, 9438293712⟩⟩⟩]

theorem compactSamplesD6Chunk093_component0_pos : compactSamplesD6Chunk093.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk093_component0_neg : compactSamplesD6Chunk093.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk093_component0 : compactSamplesD6Chunk093.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk093_component0_pos compactSamplesD6Chunk093_component0_neg

theorem compactSamplesD6Chunk093_component1_pos : compactSamplesD6Chunk093.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk093_component1_neg : compactSamplesD6Chunk093.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk093_component1 : compactSamplesD6Chunk093.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk093_component1_pos compactSamplesD6Chunk093_component1_neg

theorem compactSamplesD6Chunk093_component2_pos : compactSamplesD6Chunk093.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk093_component2_neg : compactSamplesD6Chunk093.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk093_component2 : compactSamplesD6Chunk093.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk093_component2_pos compactSamplesD6Chunk093_component2_neg

theorem compactSamplesD6Chunk093_component3_pos : compactSamplesD6Chunk093.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk093_component3_neg : compactSamplesD6Chunk093.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk093_component3 : compactSamplesD6Chunk093.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk093_component3_pos compactSamplesD6Chunk093_component3_neg

theorem compactSamplesD6Chunk093_checked : compactSamplesD6Chunk093.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk093_component0 compactSamplesD6Chunk093_component1 compactSamplesD6Chunk093_component2 compactSamplesD6Chunk093_component3

def compactSamplesD6Chunk094 : List (CompactSampleData 6) := [
  ⟨⟨![15208, 15598, 16139, 16440, 17674, 30541], 31⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9500000000⟩, ⟨9602960318, 9442738156⟩⟩⟩,
  ⟨⟨![5484, 5502, 5882, 5891, 6244, 10597], 11⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9440000000⟩, ⟨9602960318, 9433849268⟩⟩⟩]

theorem compactSamplesD6Chunk094_component0_pos : compactSamplesD6Chunk094.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk094_component0_neg : compactSamplesD6Chunk094.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk094_component0 : compactSamplesD6Chunk094.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk094_component0_pos compactSamplesD6Chunk094_component0_neg

theorem compactSamplesD6Chunk094_component1_pos : compactSamplesD6Chunk094.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk094_component1_neg : compactSamplesD6Chunk094.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk094_component1 : compactSamplesD6Chunk094.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk094_component1_pos compactSamplesD6Chunk094_component1_neg

theorem compactSamplesD6Chunk094_component2_pos : compactSamplesD6Chunk094.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk094_component2_neg : compactSamplesD6Chunk094.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk094_component2 : compactSamplesD6Chunk094.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk094_component2_pos compactSamplesD6Chunk094_component2_neg

theorem compactSamplesD6Chunk094_component3_pos : compactSamplesD6Chunk094.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk094_component3_neg : compactSamplesD6Chunk094.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk094_component3 : compactSamplesD6Chunk094.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk094_component3_pos compactSamplesD6Chunk094_component3_neg

theorem compactSamplesD6Chunk094_checked : compactSamplesD6Chunk094.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk094_component0 compactSamplesD6Chunk094_component1 compactSamplesD6Chunk094_component2 compactSamplesD6Chunk094_component3

end Goldbach.DS6.Finite
