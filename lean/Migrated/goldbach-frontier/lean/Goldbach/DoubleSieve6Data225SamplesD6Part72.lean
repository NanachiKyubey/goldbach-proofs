import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk143 : List (CompactSampleData 6) := [
  ⟨⟨![14345, 15188, 15280, 16598, 21073, 21916], 29⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7140000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![18051, 18654, 18806, 20680, 26403, 27006], 36⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7200000000, 7140000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

theorem compactSamplesD6Chunk143_component0_pos : compactSamplesD6Chunk143.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk143_component0_neg : compactSamplesD6Chunk143.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk143_component0 : compactSamplesD6Chunk143.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk143_component0_pos compactSamplesD6Chunk143_component0_neg

theorem compactSamplesD6Chunk143_component1_pos : compactSamplesD6Chunk143.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk143_component1_neg : compactSamplesD6Chunk143.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk143_component1 : compactSamplesD6Chunk143.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk143_component1_pos compactSamplesD6Chunk143_component1_neg

theorem compactSamplesD6Chunk143_component2_pos : compactSamplesD6Chunk143.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk143_component2_neg : compactSamplesD6Chunk143.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk143_component2 : compactSamplesD6Chunk143.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk143_component2_pos compactSamplesD6Chunk143_component2_neg

theorem compactSamplesD6Chunk143_component3_pos : compactSamplesD6Chunk143.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk143_component3_neg : compactSamplesD6Chunk143.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk143_component3 : compactSamplesD6Chunk143.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk143_component3_pos compactSamplesD6Chunk143_component3_neg

theorem compactSamplesD6Chunk143_checked : compactSamplesD6Chunk143.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk143_component0 compactSamplesD6Chunk143_component1 compactSamplesD6Chunk143_component2 compactSamplesD6Chunk143_component3

def compactSamplesD6Chunk144 : List (CompactSampleData 6) := [
  ⟨⟨![7089, 7209, 7329, 8044, 9887, 10842], 14⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![12146, 12386, 12506, 13824, 15610, 19928], 24⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7140000000⟩, ⟨7200000000, 7106666698⟩⟩⟩]

theorem compactSamplesD6Chunk144_component0_pos : compactSamplesD6Chunk144.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk144_component0_neg : compactSamplesD6Chunk144.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk144_component0 : compactSamplesD6Chunk144.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk144_component0_pos compactSamplesD6Chunk144_component0_neg

theorem compactSamplesD6Chunk144_component1_pos : compactSamplesD6Chunk144.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk144_component1_neg : compactSamplesD6Chunk144.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk144_component1 : compactSamplesD6Chunk144.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk144_component1_pos compactSamplesD6Chunk144_component1_neg

theorem compactSamplesD6Chunk144_component2_pos : compactSamplesD6Chunk144.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk144_component2_neg : compactSamplesD6Chunk144.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk144_component2 : compactSamplesD6Chunk144.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk144_component2_pos compactSamplesD6Chunk144_component2_neg

theorem compactSamplesD6Chunk144_component3_pos : compactSamplesD6Chunk144.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk144_component3_neg : compactSamplesD6Chunk144.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk144_component3 : compactSamplesD6Chunk144.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk144_component3_pos compactSamplesD6Chunk144_component3_neg

theorem compactSamplesD6Chunk144_checked : compactSamplesD6Chunk144.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk144_component0 compactSamplesD6Chunk144_component1 compactSamplesD6Chunk144_component2 compactSamplesD6Chunk144_component3

end Goldbach.DS6.Finite
