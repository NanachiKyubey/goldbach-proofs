import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk095 : List (CompactSampleData 6) := [
  ⟨⟨![12415, 12887, 13184, 13239, 14260, 24015], 25⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9450000000⟩, ⟨9602960318, 9448888952⟩⟩⟩,
  ⟨⟨![17949, 18311, 18682, 18978, 20580, 35100], 36⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9480000000⟩, ⟨9602960318, 9453333396⟩⟩⟩]

theorem compactSamplesD6Chunk095_component0_pos : compactSamplesD6Chunk095.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk095_component0_neg : compactSamplesD6Chunk095.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk095_component0 : compactSamplesD6Chunk095.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk095_component0_pos compactSamplesD6Chunk095_component0_neg

theorem compactSamplesD6Chunk095_component1_pos : compactSamplesD6Chunk095.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk095_component1_neg : compactSamplesD6Chunk095.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk095_component1 : compactSamplesD6Chunk095.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk095_component1_pos compactSamplesD6Chunk095_component1_neg

theorem compactSamplesD6Chunk095_component2_pos : compactSamplesD6Chunk095.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk095_component2_neg : compactSamplesD6Chunk095.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk095_component2 : compactSamplesD6Chunk095.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk095_component2_pos compactSamplesD6Chunk095_component2_neg

theorem compactSamplesD6Chunk095_component3_pos : compactSamplesD6Chunk095.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk095_component3_neg : compactSamplesD6Chunk095.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk095_component3 : compactSamplesD6Chunk095.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk095_component3_pos compactSamplesD6Chunk095_component3_neg

theorem compactSamplesD6Chunk095_checked : compactSamplesD6Chunk095.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk095_component0 compactSamplesD6Chunk095_component1 compactSamplesD6Chunk095_component2 compactSamplesD6Chunk095_component3

def compactSamplesD6Chunk096 : List (CompactSampleData 6) := [
  ⟨⟨![9650, 9714, 10071, 10103, 10818, 18044], 19⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9420000000⟩, ⟨9602960318, 9444444508⟩⟩⟩,
  ⟨⟨![6226, 6272, 6295, 6364, 6838, 11205], 12⟩, ⟨⟨9560000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9390000000⟩, ⟨9602960318, 9440000064⟩⟩⟩]

theorem compactSamplesD6Chunk096_component0_pos : compactSamplesD6Chunk096.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk096_component0_neg : compactSamplesD6Chunk096.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk096_component0 : compactSamplesD6Chunk096.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk096_component0_pos compactSamplesD6Chunk096_component0_neg

theorem compactSamplesD6Chunk096_component1_pos : compactSamplesD6Chunk096.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk096_component1_neg : compactSamplesD6Chunk096.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk096_component1 : compactSamplesD6Chunk096.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk096_component1_pos compactSamplesD6Chunk096_component1_neg

theorem compactSamplesD6Chunk096_component2_pos : compactSamplesD6Chunk096.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk096_component2_neg : compactSamplesD6Chunk096.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk096_component2 : compactSamplesD6Chunk096.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk096_component2_pos compactSamplesD6Chunk096_component2_neg

theorem compactSamplesD6Chunk096_component3_pos : compactSamplesD6Chunk096.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk096_component3_neg : compactSamplesD6Chunk096.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk096_component3 : compactSamplesD6Chunk096.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk096_component3_pos compactSamplesD6Chunk096_component3_neg

theorem compactSamplesD6Chunk096_checked : compactSamplesD6Chunk096.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk096_component0 compactSamplesD6Chunk096_component1 compactSamplesD6Chunk096_component2 compactSamplesD6Chunk096_component3

end Goldbach.DS6.Finite
