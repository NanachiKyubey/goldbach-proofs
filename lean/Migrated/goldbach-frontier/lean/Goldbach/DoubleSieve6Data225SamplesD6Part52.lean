import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk103 : List (CompactSampleData 6) := [
  ⟨⟨![5289, 5326, 5363, 5511, 6300, 11811], 11⟩, ⟨⟨9610000000, 9610000000⟩, ⟨10006666664, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9385317510⟩⟩⟩,
  ⟨⟨![5628, 6133, 6253, 6550, 6875, 11761], 12⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9520000000⟩, ⟨9602960318, 9427698472⟩⟩⟩]

theorem compactSamplesD6Chunk103_component0_pos : compactSamplesD6Chunk103.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk103_component0_neg : compactSamplesD6Chunk103.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk103_component0 : compactSamplesD6Chunk103.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk103_component0_pos compactSamplesD6Chunk103_component0_neg

theorem compactSamplesD6Chunk103_component1_pos : compactSamplesD6Chunk103.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk103_component1_neg : compactSamplesD6Chunk103.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk103_component1 : compactSamplesD6Chunk103.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk103_component1_pos compactSamplesD6Chunk103_component1_neg

theorem compactSamplesD6Chunk103_component2_pos : compactSamplesD6Chunk103.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk103_component2_neg : compactSamplesD6Chunk103.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk103_component2 : compactSamplesD6Chunk103.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk103_component2_pos compactSamplesD6Chunk103_component2_neg

theorem compactSamplesD6Chunk103_component3_pos : compactSamplesD6Chunk103.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk103_component3_neg : compactSamplesD6Chunk103.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk103_component3 : compactSamplesD6Chunk103.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk103_component3_pos compactSamplesD6Chunk103_component3_neg

theorem compactSamplesD6Chunk103_checked : compactSamplesD6Chunk103.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk103_component0 compactSamplesD6Chunk103_component1 compactSamplesD6Chunk103_component2 compactSamplesD6Chunk103_component3

def compactSamplesD6Chunk104 : List (CompactSampleData 6) := [
  ⟨⟨![10147, 10513, 10651, 11430, 12061, 20798], 21⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9550000000⟩, ⟨9602960318, 9432142916⟩⟩⟩,
  ⟨⟨![8840, 8886, 8978, 9918, 10280, 17898], 18⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9570000000⟩, ⟨9602960318, 9421547676⟩⟩⟩]

theorem compactSamplesD6Chunk104_component0_pos : compactSamplesD6Chunk104.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk104_component0_neg : compactSamplesD6Chunk104.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk104_component0 : compactSamplesD6Chunk104.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk104_component0_pos compactSamplesD6Chunk104_component0_neg

theorem compactSamplesD6Chunk104_component1_pos : compactSamplesD6Chunk104.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk104_component1_neg : compactSamplesD6Chunk104.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk104_component1 : compactSamplesD6Chunk104.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk104_component1_pos compactSamplesD6Chunk104_component1_neg

theorem compactSamplesD6Chunk104_component2_pos : compactSamplesD6Chunk104.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk104_component2_neg : compactSamplesD6Chunk104.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk104_component2 : compactSamplesD6Chunk104.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk104_component2_pos compactSamplesD6Chunk104_component2_neg

theorem compactSamplesD6Chunk104_component3_pos : compactSamplesD6Chunk104.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk104_component3_neg : compactSamplesD6Chunk104.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk104_component3 : compactSamplesD6Chunk104.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk104_component3_pos compactSamplesD6Chunk104_component3_neg

theorem compactSamplesD6Chunk104_checked : compactSamplesD6Chunk104.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk104_component0 compactSamplesD6Chunk104_component1 compactSamplesD6Chunk104_component2 compactSamplesD6Chunk104_component3

end Goldbach.DS6.Finite
