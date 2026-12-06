import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk043 : List (CompactSampleData 6) := [
  ⟨⟨![11292, 11458, 11541, 12182, 12581, 20146], 22⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9420000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![9362, 9454, 9500, 9890, 10280, 16314], 18⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9390000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk043_component0_pos : compactSamplesD6Chunk043.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk043_component0_neg : compactSamplesD6Chunk043.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk043_component0 : compactSamplesD6Chunk043.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk043_component0_pos compactSamplesD6Chunk043_component0_neg

theorem compactSamplesD6Chunk043_component1_pos : compactSamplesD6Chunk043.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk043_component1_neg : compactSamplesD6Chunk043.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk043_component1 : compactSamplesD6Chunk043.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk043_component1_pos compactSamplesD6Chunk043_component1_neg

theorem compactSamplesD6Chunk043_component2_pos : compactSamplesD6Chunk043.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk043_component2_neg : compactSamplesD6Chunk043.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk043_component2 : compactSamplesD6Chunk043.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk043_component2_pos compactSamplesD6Chunk043_component2_neg

theorem compactSamplesD6Chunk043_component3_pos : compactSamplesD6Chunk043.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk043_component3_neg : compactSamplesD6Chunk043.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk043_component3 : compactSamplesD6Chunk043.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk043_component3_pos compactSamplesD6Chunk043_component3_neg

theorem compactSamplesD6Chunk043_checked : compactSamplesD6Chunk043.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk043_component0 compactSamplesD6Chunk043_component1 compactSamplesD6Chunk043_component2 compactSamplesD6Chunk043_component3

def compactSamplesD6Chunk044 : List (CompactSampleData 6) := [
  ⟨⟨![7929, 8183, 8609, 8786, 9354, 14739], 16⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9466666720⟩⟩⟩,
  ⟨⟨![9126, 9352, 9597, 9960, 10407, 16358], 18⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9450000000⟩, ⟨9600000000, 9471111164⟩⟩⟩]

theorem compactSamplesD6Chunk044_component0_pos : compactSamplesD6Chunk044.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk044_component0_neg : compactSamplesD6Chunk044.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk044_component0 : compactSamplesD6Chunk044.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk044_component0_pos compactSamplesD6Chunk044_component0_neg

theorem compactSamplesD6Chunk044_component1_pos : compactSamplesD6Chunk044.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk044_component1_neg : compactSamplesD6Chunk044.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk044_component1 : compactSamplesD6Chunk044.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk044_component1_pos compactSamplesD6Chunk044_component1_neg

theorem compactSamplesD6Chunk044_component2_pos : compactSamplesD6Chunk044.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk044_component2_neg : compactSamplesD6Chunk044.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk044_component2 : compactSamplesD6Chunk044.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk044_component2_pos compactSamplesD6Chunk044_component2_neg

theorem compactSamplesD6Chunk044_component3_pos : compactSamplesD6Chunk044.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk044_component3_neg : compactSamplesD6Chunk044.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk044_component3 : compactSamplesD6Chunk044.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk044_component3_pos compactSamplesD6Chunk044_component3_neg

theorem compactSamplesD6Chunk044_checked : compactSamplesD6Chunk044.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk044_component0 compactSamplesD6Chunk044_component1 compactSamplesD6Chunk044_component2 compactSamplesD6Chunk044_component3

end Goldbach.DS6.Finite
