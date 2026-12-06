import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk105 : List (CompactSampleData 6) := [
  ⟨⟨![10147, 10582, 11054, 11430, 12061, 20326], 21⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9500000000⟩, ⟨9602960318, 9438293712⟩⟩⟩,
  ⟨⟨![16605, 16874, 17521, 18472, 19631, 33297], 34⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9530000000⟩, ⟨9602960318, 9442738156⟩⟩⟩]

theorem compactSamplesD6Chunk105_component0_pos : compactSamplesD6Chunk105.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk105_component0_neg : compactSamplesD6Chunk105.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk105_component0 : compactSamplesD6Chunk105.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk105_component0_pos compactSamplesD6Chunk105_component0_neg

theorem compactSamplesD6Chunk105_component1_pos : compactSamplesD6Chunk105.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk105_component1_neg : compactSamplesD6Chunk105.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk105_component1 : compactSamplesD6Chunk105.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk105_component1_pos compactSamplesD6Chunk105_component1_neg

theorem compactSamplesD6Chunk105_component2_pos : compactSamplesD6Chunk105.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk105_component2_neg : compactSamplesD6Chunk105.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk105_component2 : compactSamplesD6Chunk105.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk105_component2_pos compactSamplesD6Chunk105_component2_neg

theorem compactSamplesD6Chunk105_component3_pos : compactSamplesD6Chunk105.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk105_component3_neg : compactSamplesD6Chunk105.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk105_component3 : compactSamplesD6Chunk105.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk105_component3_pos compactSamplesD6Chunk105_component3_neg

theorem compactSamplesD6Chunk105_checked : compactSamplesD6Chunk105.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk105_component0 compactSamplesD6Chunk105_component1 compactSamplesD6Chunk105_component2 compactSamplesD6Chunk105_component3

def compactSamplesD6Chunk106 : List (CompactSampleData 6) := [
  ⟨⟨![7878, 7970, 8470, 8786, 9148, 15348], 16⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9470000000⟩, ⟨9602960318, 9433849268⟩⟩⟩,
  ⟨⟨![11803, 12256, 12562, 12998, 13842, 22939], 24⟩, ⟨⟨9530000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9480000000⟩, ⟨9602960318, 9448888952⟩⟩⟩]

theorem compactSamplesD6Chunk106_component0_pos : compactSamplesD6Chunk106.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk106_component0_neg : compactSamplesD6Chunk106.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk106_component0 : compactSamplesD6Chunk106.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk106_component0_pos compactSamplesD6Chunk106_component0_neg

theorem compactSamplesD6Chunk106_component1_pos : compactSamplesD6Chunk106.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk106_component1_neg : compactSamplesD6Chunk106.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk106_component1 : compactSamplesD6Chunk106.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk106_component1_pos compactSamplesD6Chunk106_component1_neg

theorem compactSamplesD6Chunk106_component2_pos : compactSamplesD6Chunk106.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk106_component2_neg : compactSamplesD6Chunk106.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk106_component2 : compactSamplesD6Chunk106.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk106_component2_pos compactSamplesD6Chunk106_component2_neg

theorem compactSamplesD6Chunk106_component3_pos : compactSamplesD6Chunk106.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk106_component3_neg : compactSamplesD6Chunk106.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk106_component3 : compactSamplesD6Chunk106.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk106_component3_pos compactSamplesD6Chunk106_component3_neg

theorem compactSamplesD6Chunk106_checked : compactSamplesD6Chunk106.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk106_component0 compactSamplesD6Chunk106_component1 compactSamplesD6Chunk106_component2 compactSamplesD6Chunk106_component3

end Goldbach.DS6.Finite
