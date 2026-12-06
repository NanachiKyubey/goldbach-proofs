import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk153 : List (CompactSampleData 6) := [
  ⟨⟨![15834, 16353, 17192, 18786, 23258, 23777], 32⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7200000000, 7160000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![11733, 12047, 13138, 14209, 16219, 19054], 24⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk153_component0_pos : compactSamplesD6Chunk153.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk153_component0_neg : compactSamplesD6Chunk153.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk153_component0 : compactSamplesD6Chunk153.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk153_component0_pos compactSamplesD6Chunk153_component0_neg

theorem compactSamplesD6Chunk153_component1_pos : compactSamplesD6Chunk153.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk153_component1_neg : compactSamplesD6Chunk153.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk153_component1 : compactSamplesD6Chunk153.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk153_component1_pos compactSamplesD6Chunk153_component1_neg

theorem compactSamplesD6Chunk153_component2_pos : compactSamplesD6Chunk153.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk153_component2_neg : compactSamplesD6Chunk153.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk153_component2 : compactSamplesD6Chunk153.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk153_component2_pos compactSamplesD6Chunk153_component2_neg

theorem compactSamplesD6Chunk153_component3_pos : compactSamplesD6Chunk153.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk153_component3_neg : compactSamplesD6Chunk153.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk153_component3 : compactSamplesD6Chunk153.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk153_component3_pos compactSamplesD6Chunk153_component3_neg

theorem compactSamplesD6Chunk153_checked : compactSamplesD6Chunk153.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk153_component0 compactSamplesD6Chunk153_component1 compactSamplesD6Chunk153_component2 compactSamplesD6Chunk153_component3

def compactSamplesD6Chunk154 : List (CompactSampleData 6) := [
  ⟨⟨![13793, 14227, 15114, 16445, 17980, 23241], 28⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![7924, 8470, 8786, 9148, 11590, 11682], 16⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7130000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

theorem compactSamplesD6Chunk154_component0_pos : compactSamplesD6Chunk154.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk154_component0_neg : compactSamplesD6Chunk154.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk154_component0 : compactSamplesD6Chunk154.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk154_component0_pos compactSamplesD6Chunk154_component0_neg

theorem compactSamplesD6Chunk154_component1_pos : compactSamplesD6Chunk154.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk154_component1_neg : compactSamplesD6Chunk154.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk154_component1 : compactSamplesD6Chunk154.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk154_component1_pos compactSamplesD6Chunk154_component1_neg

theorem compactSamplesD6Chunk154_component2_pos : compactSamplesD6Chunk154.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk154_component2_neg : compactSamplesD6Chunk154.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk154_component2 : compactSamplesD6Chunk154.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk154_component2_pos compactSamplesD6Chunk154_component2_neg

theorem compactSamplesD6Chunk154_component3_pos : compactSamplesD6Chunk154.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk154_component3_neg : compactSamplesD6Chunk154.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk154_component3 : compactSamplesD6Chunk154.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk154_component3_pos compactSamplesD6Chunk154_component3_neg

theorem compactSamplesD6Chunk154_checked : compactSamplesD6Chunk154.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk154_component0 compactSamplesD6Chunk154_component1 compactSamplesD6Chunk154_component2 compactSamplesD6Chunk154_component3

end Goldbach.DS6.Finite
