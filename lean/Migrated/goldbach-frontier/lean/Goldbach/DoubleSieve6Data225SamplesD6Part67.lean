import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk133 : List (CompactSampleData 6) := [
  ⟨⟨![7565, 8659, 8912, 9955, 10051, 12458], 16⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7130000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![12217, 13466, 13750, 14878, 15150, 20539], 25⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7219999998, 7130000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk133_component0_pos : compactSamplesD6Chunk133.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk133_component0_neg : compactSamplesD6Chunk133.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk133_component0 : compactSamplesD6Chunk133.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk133_component0_pos compactSamplesD6Chunk133_component0_neg

theorem compactSamplesD6Chunk133_component1_pos : compactSamplesD6Chunk133.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk133_component1_neg : compactSamplesD6Chunk133.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk133_component1 : compactSamplesD6Chunk133.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk133_component1_pos compactSamplesD6Chunk133_component1_neg

theorem compactSamplesD6Chunk133_component2_pos : compactSamplesD6Chunk133.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk133_component2_neg : compactSamplesD6Chunk133.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk133_component2 : compactSamplesD6Chunk133.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk133_component2_pos compactSamplesD6Chunk133_component2_neg

theorem compactSamplesD6Chunk133_component3_pos : compactSamplesD6Chunk133.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk133_component3_neg : compactSamplesD6Chunk133.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk133_component3 : compactSamplesD6Chunk133.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk133_component3_pos compactSamplesD6Chunk133_component3_neg

theorem compactSamplesD6Chunk133_checked : compactSamplesD6Chunk133.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk133_component0 compactSamplesD6Chunk133_component1 compactSamplesD6Chunk133_component2 compactSamplesD6Chunk133_component3

def compactSamplesD6Chunk134 : List (CompactSampleData 6) := [
  ⟨⟨![5616, 6624, 6736, 7488, 7584, 9152], 12⟩, ⟨⟨7130000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7140000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![5639, 6582, 6750, 7396, 7538, 9295], 12⟩, ⟨⟨7130000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

theorem compactSamplesD6Chunk134_component0_pos : compactSamplesD6Chunk134.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk134_component0_neg : compactSamplesD6Chunk134.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk134_component0 : compactSamplesD6Chunk134.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk134_component0_pos compactSamplesD6Chunk134_component0_neg

theorem compactSamplesD6Chunk134_component1_pos : compactSamplesD6Chunk134.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk134_component1_neg : compactSamplesD6Chunk134.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk134_component1 : compactSamplesD6Chunk134.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk134_component1_pos compactSamplesD6Chunk134_component1_neg

theorem compactSamplesD6Chunk134_component2_pos : compactSamplesD6Chunk134.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk134_component2_neg : compactSamplesD6Chunk134.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk134_component2 : compactSamplesD6Chunk134.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk134_component2_pos compactSamplesD6Chunk134_component2_neg

theorem compactSamplesD6Chunk134_component3_pos : compactSamplesD6Chunk134.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk134_component3_neg : compactSamplesD6Chunk134.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk134_component3 : compactSamplesD6Chunk134.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk134_component3_pos compactSamplesD6Chunk134_component3_neg

theorem compactSamplesD6Chunk134_checked : compactSamplesD6Chunk134.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk134_component0 compactSamplesD6Chunk134_component1 compactSamplesD6Chunk134_component2 compactSamplesD6Chunk134_component3

end Goldbach.DS6.Finite
