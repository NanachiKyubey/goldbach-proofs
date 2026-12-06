import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk135 : List (CompactSampleData 6) := [
  ⟨⟨![8636, 9936, 10104, 10606, 10952, 14566], 18⟩, ⟨⟨7130000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7140000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![4686, 5219, 5265, 5706, 7539, 7585], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7094365110⟩⟩⟩]

theorem compactSamplesD6Chunk135_component0_pos : compactSamplesD6Chunk135.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk135_component0_neg : compactSamplesD6Chunk135.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk135_component0 : compactSamplesD6Chunk135.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk135_component0_pos compactSamplesD6Chunk135_component0_neg

theorem compactSamplesD6Chunk135_component1_pos : compactSamplesD6Chunk135.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk135_component1_neg : compactSamplesD6Chunk135.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk135_component1 : compactSamplesD6Chunk135.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk135_component1_pos compactSamplesD6Chunk135_component1_neg

theorem compactSamplesD6Chunk135_component2_pos : compactSamplesD6Chunk135.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk135_component2_neg : compactSamplesD6Chunk135.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk135_component2 : compactSamplesD6Chunk135.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk135_component2_pos compactSamplesD6Chunk135_component2_neg

theorem compactSamplesD6Chunk135_component3_pos : compactSamplesD6Chunk135.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk135_component3_neg : compactSamplesD6Chunk135.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk135_component3 : compactSamplesD6Chunk135.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk135_component3_pos compactSamplesD6Chunk135_component3_neg

theorem compactSamplesD6Chunk135_checked : compactSamplesD6Chunk135.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk135_component0 compactSamplesD6Chunk135_component1 compactSamplesD6Chunk135_component2 compactSamplesD6Chunk135_component3

def compactSamplesD6Chunk136 : List (CompactSampleData 6) := [
  ⟨⟨![7043, 7650, 7770, 8610, 11190, 11737], 15⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7206666666, 7180000000⟩, ⟨7200000000, 7089920666⟩⟩⟩,
  ⟨⟨![3823, 3897, 3971, 4602, 5938, 6569], 8⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7599999972⟩, ⟨7206666666, 7200000000⟩, ⟨7200000000, 7085992094⟩⟩⟩]

theorem compactSamplesD6Chunk136_component0_pos : compactSamplesD6Chunk136.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk136_component0_neg : compactSamplesD6Chunk136.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk136_component0 : compactSamplesD6Chunk136.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk136_component0_pos compactSamplesD6Chunk136_component0_neg

theorem compactSamplesD6Chunk136_component1_pos : compactSamplesD6Chunk136.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk136_component1_neg : compactSamplesD6Chunk136.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk136_component1 : compactSamplesD6Chunk136.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk136_component1_pos compactSamplesD6Chunk136_component1_neg

theorem compactSamplesD6Chunk136_component2_pos : compactSamplesD6Chunk136.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk136_component2_neg : compactSamplesD6Chunk136.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk136_component2 : compactSamplesD6Chunk136.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk136_component2_pos compactSamplesD6Chunk136_component2_neg

theorem compactSamplesD6Chunk136_component3_pos : compactSamplesD6Chunk136.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk136_component3_neg : compactSamplesD6Chunk136.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk136_component3 : compactSamplesD6Chunk136.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk136_component3_pos compactSamplesD6Chunk136_component3_neg

theorem compactSamplesD6Chunk136_checked : compactSamplesD6Chunk136.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk136_component0 compactSamplesD6Chunk136_component1 compactSamplesD6Chunk136_component2 compactSamplesD6Chunk136_component3

end Goldbach.DS6.Finite
