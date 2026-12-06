import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk169 : List (CompactSampleData 6) := [
  ⟨⟨![14872, 15966, 16246, 18326, 19373, 19617], 29⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7180000000⟩, ⟨7200000000, 7088888922⟩⟩⟩,
  ⟨⟨![6797, 7134, 7302, 7808, 8374, 9385], 13⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

theorem compactSamplesD6Chunk169_component0_pos : compactSamplesD6Chunk169.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk169_component0_neg : compactSamplesD6Chunk169.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk169_component0 : compactSamplesD6Chunk169.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk169_component0_pos compactSamplesD6Chunk169_component0_neg

theorem compactSamplesD6Chunk169_component1_pos : compactSamplesD6Chunk169.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk169_component1_neg : compactSamplesD6Chunk169.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk169_component1 : compactSamplesD6Chunk169.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk169_component1_pos compactSamplesD6Chunk169_component1_neg

theorem compactSamplesD6Chunk169_component2_pos : compactSamplesD6Chunk169.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk169_component2_neg : compactSamplesD6Chunk169.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk169_component2 : compactSamplesD6Chunk169.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk169_component2_pos compactSamplesD6Chunk169_component2_neg

theorem compactSamplesD6Chunk169_component3_pos : compactSamplesD6Chunk169.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk169_component3_neg : compactSamplesD6Chunk169.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk169_component3 : compactSamplesD6Chunk169.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk169_component3_pos compactSamplesD6Chunk169_component3_neg

theorem compactSamplesD6Chunk169_checked : compactSamplesD6Chunk169.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk169_component0 compactSamplesD6Chunk169_component1 compactSamplesD6Chunk169_component2 compactSamplesD6Chunk169_component3

def compactSamplesD6Chunk170 : List (CompactSampleData 6) := [
  ⟨⟨![7414, 7728, 7840, 8244, 8680, 10494], 14⟩, ⟨⟨7090000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7180000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![4346, 4458, 4500, 4556, 5456, 5484], 8⟩, ⟨⟨7080000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7190000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

theorem compactSamplesD6Chunk170_component0_pos : compactSamplesD6Chunk170.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk170_component0_neg : compactSamplesD6Chunk170.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk170_component0 : compactSamplesD6Chunk170.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk170_component0_pos compactSamplesD6Chunk170_component0_neg

theorem compactSamplesD6Chunk170_component1_pos : compactSamplesD6Chunk170.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk170_component1_neg : compactSamplesD6Chunk170.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk170_component1 : compactSamplesD6Chunk170.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk170_component1_pos compactSamplesD6Chunk170_component1_neg

theorem compactSamplesD6Chunk170_component2_pos : compactSamplesD6Chunk170.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk170_component2_neg : compactSamplesD6Chunk170.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk170_component2 : compactSamplesD6Chunk170.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk170_component2_pos compactSamplesD6Chunk170_component2_neg

theorem compactSamplesD6Chunk170_component3_pos : compactSamplesD6Chunk170.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk170_component3_neg : compactSamplesD6Chunk170.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk170_component3 : compactSamplesD6Chunk170.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk170_component3_pos compactSamplesD6Chunk170_component3_neg

theorem compactSamplesD6Chunk170_checked : compactSamplesD6Chunk170.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk170_component0 compactSamplesD6Chunk170_component1 compactSamplesD6Chunk170_component2 compactSamplesD6Chunk170_component3

end Goldbach.DS6.Finite
