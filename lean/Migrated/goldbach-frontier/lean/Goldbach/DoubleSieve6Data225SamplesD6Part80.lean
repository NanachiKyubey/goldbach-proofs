import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk159 : List (CompactSampleData 6) := [
  ⟨⟨![14512, 15712, 16168, 17948, 19246, 24414], 30⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7180000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![9316, 10186, 10456, 10994, 13641, 13807], 19⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7150000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

theorem compactSamplesD6Chunk159_component0_pos : compactSamplesD6Chunk159.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk159_component0_neg : compactSamplesD6Chunk159.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk159_component0 : compactSamplesD6Chunk159.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk159_component0_pos compactSamplesD6Chunk159_component0_neg

theorem compactSamplesD6Chunk159_component1_pos : compactSamplesD6Chunk159.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk159_component1_neg : compactSamplesD6Chunk159.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk159_component1 : compactSamplesD6Chunk159.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk159_component1_pos compactSamplesD6Chunk159_component1_neg

theorem compactSamplesD6Chunk159_component2_pos : compactSamplesD6Chunk159.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk159_component2_neg : compactSamplesD6Chunk159.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk159_component2 : compactSamplesD6Chunk159.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk159_component2_pos compactSamplesD6Chunk159_component2_neg

theorem compactSamplesD6Chunk159_component3_pos : compactSamplesD6Chunk159.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk159_component3_neg : compactSamplesD6Chunk159.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk159_component3 : compactSamplesD6Chunk159.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk159_component3_pos compactSamplesD6Chunk159_component3_neg

theorem compactSamplesD6Chunk159_checked : compactSamplesD6Chunk159.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk159_component0 compactSamplesD6Chunk159_component1 compactSamplesD6Chunk159_component2 compactSamplesD6Chunk159_component3

def compactSamplesD6Chunk160 : List (CompactSampleData 6) := [
  ⟨⟨![17660, 19337, 19762, 21442, 24567, 26832], 36⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7150000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![12191, 12645, 13054, 14027, 17121, 17362], 24⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7150000000⟩, ⟨7200000000, 7088888922⟩⟩⟩]

theorem compactSamplesD6Chunk160_component0_pos : compactSamplesD6Chunk160.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk160_component0_neg : compactSamplesD6Chunk160.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk160_component0 : compactSamplesD6Chunk160.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk160_component0_pos compactSamplesD6Chunk160_component0_neg

theorem compactSamplesD6Chunk160_component1_pos : compactSamplesD6Chunk160.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk160_component1_neg : compactSamplesD6Chunk160.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk160_component1 : compactSamplesD6Chunk160.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk160_component1_pos compactSamplesD6Chunk160_component1_neg

theorem compactSamplesD6Chunk160_component2_pos : compactSamplesD6Chunk160.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk160_component2_neg : compactSamplesD6Chunk160.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk160_component2 : compactSamplesD6Chunk160.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk160_component2_pos compactSamplesD6Chunk160_component2_neg

theorem compactSamplesD6Chunk160_component3_pos : compactSamplesD6Chunk160.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk160_component3_neg : compactSamplesD6Chunk160.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk160_component3 : compactSamplesD6Chunk160.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk160_component3_pos compactSamplesD6Chunk160_component3_neg

theorem compactSamplesD6Chunk160_checked : compactSamplesD6Chunk160.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk160_component0 compactSamplesD6Chunk160_component1 compactSamplesD6Chunk160_component2 compactSamplesD6Chunk160_component3

end Goldbach.DS6.Finite
